import Langlands.Endoscopy.Weighted.FacetJumpProjection
import Langlands.Endoscopy.Weighted.FacetJumpSplitting
import Langlands.Endoscopy.Weighted.FacetJumpTransport
import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Removing the unipotent factor from a chart lattice comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

section General

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Invariance in one direction under a unipotent operator implies invariance
under the inverse. The induction uses the nilpotence degree on each vector. -/
theorem adjoint_mem_of_inv_mem_unipotent [LocallyOfFiniteType G.X.hom]
    {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {u : rationalPoints G}
    (hu : u ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)))
    {M : Submodule 𝒪[F] (GenericLie 𝒪[F] G)}
    (h : ∀ Y ∈ M, GenericLie.adjoint 𝒪[F] u⁻¹ Y ∈ M) {X : GenericLie 𝒪[F] G} (hX : X ∈ M) :
    GenericLie.adjoint 𝒪[F] u X ∈ M := by
  let N := adjoint G F (AffineWeil.sectionsCoeffEquiv F G u⁻¹) - 1
  let E := GenericLie.equiv 𝒪[F] G
  have hN (Y : GenericLie 𝒪[F] G) : N (E Y) = E (GenericLie.adjoint 𝒪[F] u⁻¹ Y - Y) := rfl
  obtain ⟨k, hk⟩ : IsNilpotent N := Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent ν
    (Subgroup.inv_mem _ hu)
  have hnil : (N ^ k) (E X) = 0 := by rw [hk, LinearMap.zero_apply]
  clear hk
  induction k generalizing X with
  | zero =>
    rw [pow_zero, Module.End.one_apply, LinearEquiv.map_eq_zero_iff] at hnil
    rw [hnil, map_zero]
    exact M.zero_mem
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, hN] at hnil
    have h' := ih (M.sub_mem (h X hX) hX) hnil
    rw [map_sub, genericAdjoint_apply_inv] at h'
    simpa only [sub_sub_cancel] using M.sub_mem hX h'

end General

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {Bd : KPBuildingDatum C.G} {v : ToralPoint D ℚ}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} {x : Bd.base.Apartment} {g u : rationalPoints C.G}
  {ν : cocharacterLattice Bd.base.S} {hP : Bd.base.SatisfiesApartmentAxioms}

local notation "K" => SeparableClosure F

/-- For a relative weight vector we can remove the unipotent on the chart
side by projecting to the corresponding cocharacter weight. -/
theorem inv_unipotent_mem_of_weight
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (e : Bd.base.S ≅ T) (he : Bd.base.i ≫ (C.G.innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ a)
    (hu : u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ Bd.base.i)).carrier (Over.mk (𝟙 _)))
    (hl : C.KPLatticeAt Bd hP v x (g * u)) (d : ℚ) {X : GenericLie 𝒪[F] C.G}
    (hX : X ∈ (kpLieFiltration Bd hP).lieFiltrationReal x d)
    {b : characterLattice Bd.base.S} (hb : GenericLie.equiv 𝒪[F] C.G X ∈ weightSpace Bd.base.i b) :
    GenericLie.adjoint 𝒪[F] u⁻¹ X ∈ (kpLieFiltration Bd hP).lieFiltrationReal x d := by
  let Y := GenericLie.equiv 𝒪[F] C.G (GenericLie.adjoint 𝒪[F] g X)
  let t := rationalPoints.map (C.G.innerIso g).hom u
  let ζ := ν ≫ e.hom
  let φ := CommGroupScheme.groupHom ζ ≫ a
  have ht : t ∈ (Dynamic.unipotent φ).carrier (Over.mk (𝟙 _)) := by
    have hφ : (CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso g).hom = φ := by
      rw [Category.assoc, he, ← Category.assoc]
      rfl
    have ht' := Dynamic.unipotent_le_comap (CommGroupScheme.groupHom ν ≫ Bd.base.i)
      (C.G.innerIso g).hom (Over.mk (𝟙 _)) hu
    rw [SubgroupFunctor.mem_comap, hφ] at ht'
    exact ht'
  have hY : Y ∈ weightSpace a (characterLattice.congr e b) := by
    unfold Y
    rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply,
      ← constantPoint_eq_sectionsCoeffEquiv, ← Lie.targetMapLinear_innerIso]
    exact lieKernelHomLinear_mem_weightSpace_of_transport e (C.G.innerIso g).hom he b hb
  have hw : Y ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of F))
      (latticePairing T (characterLattice.congr e b) ζ)) := by
    have := weightSpace_le_comp ζ a (characterLattice.congr e b) hY
    rwa [latticePairing_apply, Gm.powerHom_gmEndEquiv]
  have htrans : C.splitBound v d (GeometricLie.extend K C.G (t • Y)).val := by
    rw [hl d, genericEquiv_symm_smul]
    unfold Y t
    rw [LinearEquiv.symm_apply_apply, rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, ← GenericLie.adjoint_mul, inv_mul_cancel_left, genericAdjoint_inv_apply]
    exact hX
  have hbound := (C.inApartment_restrict ha hs ζ).splitBound_of_unipotent_smul ht hw htrans
  have hm := (hl d Y).mp hbound
  unfold Y at hm
  rwa [LinearEquiv.symm_apply_apply, mul_inv_rev, GenericLie.adjoint_mul,
    genericAdjoint_inv_apply] at hm

/-- Remove the Iwasawa unipotent from the comparison at every rational depth.
For negative depths the test for membership shifts to nonnegative depth by an
integer and multiplies by elements of the corresponding ideal power. -/
theorem KPLatticeAt.remove_dynamic_unipotent
    (hl : C.KPLatticeAt Bd hP v x (g * u))
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible) (h2 : IsUnit (2 : 𝒪[F]))
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (e : Bd.base.S ≅ T) (he : Bd.base.i ≫ (C.G.innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ a)
    (hu : u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ Bd.base.i)).carrier (Over.mk (𝟙 _))) :
    C.KPLatticeAt Bd hP v x g := by
  have : Smooth C.G.X.hom := C.redG.smooth
  let L := kpLieFiltration Bd hP
  intro d X
  let r := shiftedIndex (d : ℝ)
  let q : ℚ := d + indexShift (d : ℝ)
  have hr : L.lieFiltrationReal x q = L.lieFiltration x r := by
    have hqr : (q : ℝ) = (r : ℝ) := by
      change ((d + (indexShift (d : ℝ) : ℚ) : ℚ) : ℝ) = (d : ℝ) + indexShift (d : ℝ)
      push_cast
      rfl
    rw [hqr, L.lieFiltrationReal_coe]
  have hshift : L.lieFiltration x r ≤ (L.lieFiltration x r).comap
      (GenericLie.adjoint 𝒪[F] u⁻¹) := by
    refine hL.le_of_weight_vectors hP h2 x r _ fun Y hY b hb => ?_
    change GenericLie.adjoint 𝒪[F] u⁻¹ Y ∈ L.lieFiltration x r
    rw [← hr] at hY ⊢
    exact inv_unipotent_mem_of_weight ha hs e he hu hl q hY hb
  have hinv : ∀ Y ∈ L.lieFiltrationReal x d,
      GenericLie.adjoint 𝒪[F] u⁻¹ Y ∈ L.lieFiltrationReal x d := by
    intro Y hY
    rw [mem_lieFiltrationReal] at hY ⊢
    intro c hc
    rw [← map_smul]
    exact hshift (hY c hc)
  rw [hl d X, mul_inv_rev, GenericLie.adjoint_mul]
  refine ⟨fun h => ?_, hinv _⟩
  have hm := adjoint_mem_of_inv_mem_unipotent hu hinv h
  rwa [genericAdjoint_apply_inv] at hm

end Chart
end Langlands.Endoscopy.Weighted.Facet
