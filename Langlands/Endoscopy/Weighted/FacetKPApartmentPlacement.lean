import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Endoscopy.Weighted.FacetRootLatticeWeights
import Langlands.Endoscopy.Weighted.FacetSplitBoundWeight
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Geometry.Building.AffineIwahoriTitsBuildingProof
import Langlands.Geometry.Building.UnipotentNormalizerCosetReduction
import Langlands.Geometry.Building.IwasawaDecompositionProof
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Locating a chart point in the apartment of its maximal split torus -/

noncomputable section
universe i x y r u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Facet
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 160000

section Building
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (M : ParahoricBuildingData G)

/-- Iwasawa decomposition at a chamber incident to the point. -/
private theorem exists_unipotent_translate (hM : M.SatisfiesApartmentAxioms)
    {ν : cocharacterLattice M.S} (hν : IsGenericCocharacter M.i ν) (y : M.ReducedBuilding) :
    ∃ x : M.Apartment, ∃ g : rationalPoints G,
      g ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ M.i)).carrier (Over.mk (𝟙 _)) ∧
      y = g • M.apartmentMap x := by
  obtain ⟨a, z, rfl⟩ := M.exists_smul_apartmentMap y
  have hΨ := M.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs M.hasOppositeFactorPairs
  obtain ⟨c, hc, hz⟩ := hΨ.exists_regularPoint_closure z
  have hC : AffineRootSystem.IsChamber M.affineRoots (AffineRootSystem.facet M.affineRoots c) :=
    ⟨c, hc, rfl⟩
  obtain ⟨g, hg, n, p, hp, rfl⟩ := iwasawaDecomposition F G M
    Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer inferInstance hM _ ν hC hν a
  have hfix := M.mem_fixer.mp (M.parahoric_le_fixer_of_mem_facetClosure hM hz hp)
  refine ⟨n • z, g, M.standardUnipotentPoints_empty_le_dynamic ν hg, ?_⟩
  rw [mul_smul, hfix, mul_smul, M.normalizer_smul_apartmentMap]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a unipotent operator, invariance under the inverse implies equality. Descend
through the powers of the difference from the identity. -/
private theorem map_genericAdjoint_eq_of_inverse_mem (g : rationalPoints G)
    (hn : IsNilpotent (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g⁻¹) - 1))
    (V : Submodule 𝒪[F] (GenericLie 𝒪[F] G))
    (h : ∀ X ∈ V, GenericLie.adjoint 𝒪[F] g⁻¹ X ∈ V) :
    V.map (GenericLie.adjoint 𝒪[F] g) = V := by
  let E := GenericLie.equiv 𝒪[F] G
  let N := adjoint G F (AffineWeil.sectionsCoeffEquiv F G g⁻¹) - 1
  have step (n : ℕ) (X : GenericLie 𝒪[F] G) (hX : X ∈ V) (hz : (N ^ n) (E X) = 0) :
      GenericLie.adjoint 𝒪[F] g X ∈ V := by
    induction n generalizing X with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hz
      rw [E.map_eq_zero_iff.mp hz, map_zero]
      exact V.zero_mem
    | succ n ih =>
      let Y := GenericLie.adjoint 𝒪[F] g⁻¹ X - X
      have he : E Y = N (E X) := by
        dsimp only [E, Y, N]
        rw [map_sub, GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply,
          LinearMap.sub_apply, Module.End.one_apply]
      have hy := ih Y (V.sub_mem (h X hX) hX) (by rwa [he, ← Module.End.mul_apply, ← pow_succ])
      have hsub := V.sub_mem hX hy
      dsimp only [Y] at hsub
      rwa [map_sub, genericAdjoint_apply_inv, sub_sub_cancel] at hsub
  obtain ⟨n, hn⟩ := hn
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact step n X hX (by rw [show N ^ n = 0 from hn]; rfl)
  · exact fun X hX => (mem_map_genericAdjoint g V X).mpr (h X hX)

end Building

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {v : ToralPoint D ℚ} [IsAffineHom C.G.X.hom]
  {Bd : KPBuildingDatum C.G} {hM : Bd.base.SatisfiesApartmentAxioms}

local notation "L" => kpLieFiltration Bd hM
local notation "K" => SeparableClosure F
local notation "E" => GenericLie.equiv 𝒪[F] C.G
local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)

/-- Move the lattice comparison to any presentation of the same building point. -/
private theorem KPPoint.bound_iff (p : C.KPPoint Bd hM v) (hL : (L).IsAdjointCompatible)
    {x : Bd.base.Apartment} {b : rationalPoints C.G}
    (he : p.g • Bd.base.apartmentMap p.x = b • Bd.base.apartmentMap x) (d : ℚ)
    (X : RationalLie.Space C.G) :
    C.splitBound v d (extLie X) ↔ GenericLie.adjoint 𝒪[F] b⁻¹ ((E).symm X) ∈
      (L).lieFiltrationReal x (d : ℝ) := by
  change C.splitBound v d (GeometricLie.extend K C.G X).val ↔ _
  rw [p.lattice d X, ← mem_map_genericAdjoint, ← mem_map_genericAdjoint,
    ← lieFiltrationOnBuilding_smul_apartmentMap hL, ← lieFiltrationOnBuilding_smul_apartmentMap hL, he]

/-- Extract the original vector from its unipotent translate after moving to chart
coordinates. At nonnegative depth it suffices to do this on homogeneous generators. -/
private theorem KPPoint.inv_preserves_nonneg (p : C.KPPoint Bd hM v) (hL : (L).IsAdjointCompatible)
    (h2 : IsUnit (2 : 𝒪[F])) {ν : cocharacterLattice Bd.base.S} (hν : IsGenericCocharacter Bd.base.i ν)
    {x : Bd.base.Apartment} {h g : rationalPoints C.G}
    (he : p.g • Bd.base.apartmentMap p.x = (h * g) • Bd.base.apartmentMap x)
    (hg : g ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ Bd.base.i)).carrier (Over.mk (𝟙 _)))
    {w : D.X →ₗ[ℤ] ℤ}
    (hc : C.InApartment ((CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso h).hom) w)
    (d : ℚ) (t : NNReal) (ht : (t : ℝ) = (d : ℝ)) :
    (L).lieFiltration x t ≤ ((L).lieFiltration x t).comap (GenericLie.adjoint 𝒪[F] g⁻¹) := by
  refine lieFiltration_le_of_weight_vectors hM hL h2 hν x t _ ?_
  intro X hx n hX
  have hb := p.bound_iff hL he d
  have hb' (a : rationalPoints C.G) : C.splitBound v d
      (extLie (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G a) (E X))) ↔
      GenericLie.adjoint 𝒪[F] (h * g)⁻¹ (GenericLie.adjoint 𝒪[F] a X) ∈ (L).lieFiltration x t := by
    rw [hb, ← ht, lieFiltrationReal_coe]
    rfl
  have h1 := (hb' (h * g)).mpr (by rwa [genericAdjoint_inv_apply])
  have h0 := (hb' h).mp (InApartment.splitBound_remove_unipotent h hc hg hX h1)
  rw [← GenericLie.adjoint_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] at h0
  exact h0

/-- The chosen point belongs to the apartment obtained with any conjugating point
carrying the distinguished split torus to the chart split torus. -/
theorem KPPoint.apartment_placement (p : C.KPPoint Bd hM v) (hL : (L).IsAdjointCompatible)
    (hsep : ∀ y z : Bd.base.ReducedBuilding,
      (∀ d : ℚ, lieFiltrationOnBuilding hL y d = lieFiltrationOnBuilding hL z d) → y = z)
    (h2 : IsUnit (2 : 𝒪[F]))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (h : rationalPoints C.G) (e : Bd.base.S ≅ T)
    (he : Bd.base.i ≫ (C.G.innerIso h).hom = CommGroupScheme.groupHom e.hom ≫ a) :
    ∃ x : Bd.base.Apartment, p.g • Bd.base.apartmentMap p.x = h • Bd.base.apartmentMap x := by
  have : Smooth C.G.X.hom := C.redG.smooth
  obtain ⟨ν, hν⟩ := Bd.base.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter Bd.base.i
  obtain ⟨x, g, hg, hy⟩ := exists_unipotent_translate Bd.base hM hν (h⁻¹ • (p.g • Bd.base.apartmentMap p.x))
  have hy' : p.g • Bd.base.apartmentMap p.x = (h * g) • Bd.base.apartmentMap x := by
    rw [mul_smul, ← hy, smul_inv_smul]
  have hc := C.inApartment_restrict ha hsub (cocharacterLattice.congr e ν)
  have he' : (CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso h).hom =
      CommGroupScheme.groupHom (cocharacterLattice.congr e ν) ≫ a := by
    rw [Category.assoc, he, ← Category.assoc]
    rfl
  rw [← he'] at hc
  have hn := Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent _
    (((Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ Bd.base.i)).carrier (Over.mk (𝟙 _))).inv_mem hg)
  refine ⟨x, ?_⟩
  rw [hy', mul_smul]
  refine congrArg (h • ·) (hsep _ _ fun d => ?_)
  rw [lieFiltrationOnBuilding_smul_apartmentMap, lieFiltrationOnBuilding_apartmentMap]
  apply map_genericAdjoint_eq_of_inverse_mem g hn
  intro X hX
  rw [mem_lieFiltrationReal] at hX ⊢
  intro c hcu
  rw [← map_smul]
  have hindex : ((shiftedIndex (d : ℝ) : NNReal) : ℝ) = ((d + indexShift (d : ℝ) : ℚ) : ℝ) := by
    rw [Rat.cast_add, Rat.cast_natCast]
    rfl
  exact p.inv_preserves_nonneg hL h2 hν hy' hg hc _ _ hindex (hX c hcu)

end Chart
end Langlands.Endoscopy.Weighted.Facet
