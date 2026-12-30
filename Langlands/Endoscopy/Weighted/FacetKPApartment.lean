import Langlands.Endoscopy.Weighted.FacetKPApartmentWeights
import Langlands.Geometry.Building.AffineIwahoriTitsBuildingProof
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.IwasawaDecompositionProof
import Langlands.GroupScheme.Rational.BruhatOppositeCellReduction
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison

/-! # A common translating element for the chart lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open ParahoricBuildingData.LieFiltrationData
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F]

section Projection

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A condition on the rational Lie algebra is preserved under each projection
onto a cocharacter weight space. -/
def StableUnderWeightParts {N : ℕ} (c : Lie.FiniteCoordinates G N)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (p : RationalLie.Space G → Prop) : Prop :=
  ∀ n X, p X → p (c.weightPart F ν n X)

/-- If a unipotent element takes one graded subset into another, and the
target is closed under addition and contains zero, there is already inclusion.
Indeed the diagonal blocks of the adjoint operator sum to the identity. -/
theorem graded_subset_of_unipotent
    {N : ℕ} (c : Lie.FiniteCoordinates G N) (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {u : rationalPoints G} (hu : u ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)))
    (p q : RationalLie.Space G → Prop)
    (hp : StableUnderWeightParts c ν p)
    (hq : StableUnderWeightParts c ν q)
    (hzero : q 0) (hadd : ∀ X Y, q X → q Y → q (X + Y))
    (hm : ∀ X, p X → q (u • X)) (X : RationalLie.Space G) (hX : p X) : q X := by
  have he (n : ℤ) : c.weightPart F ν n (u • (c.weightPart F ν n X)) =
      c.weightPart F ν n X := by
    have e := c.weightPart_mul_adjoint_mul_of_mem_unipotent F ν
      (AffineWeil.sectionsCoeffEquiv F G u) (by
        rw [← constantPoint_eq_sectionsCoeffEquiv]
        exact (Dynamic.unipotent ν).constantPoint_mem _ hu) n
    exact DFunLike.congr_fun e X
  have hsum := c.sum_weightPart F ν
  have aux : ∀ s : Finset ℤ, q ((∑ n ∈ s, c.weightPart F ν n) X) := by
    intro s
    rw [LinearMap.sum_apply]
    refine Finset.sum_induction _ q hadd hzero ?_
    intro n _
    rw [← he n]
    exact hq n _ (hm _ (hp n X hX))
  exact (show q ((1 : Module.End F (RationalLie.Space G)) X) by rw [← hsum]; exact aux _)

end Projection

namespace Chart

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {Bd : KPBuildingDatum C.G} {hP : Bd.base.SatisfiesApartmentAxioms}
  {v : ToralPoint D ℚ}

/-- Changing the representative of the same reduced building point does not
change the lattice comparison. -/
theorem KPLatticeAt.of_eq_smul_apartmentMap
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible)
    {x y : Bd.base.Apartment} {g h : rationalPoints C.G}
    (hl : C.KPLatticeAt Bd hP v x g)
    (he : g • Bd.base.apartmentMap x = h • Bd.base.apartmentMap y) :
    C.KPLatticeAt Bd hP v y h := by
  intro t X
  rw [hl t X, ← mem_map_genericAdjoint g, ← mem_map_genericAdjoint h,
    ← lieFiltrationOnBuilding_smul_apartmentMap hL,
    ← lieFiltrationOnBuilding_smul_apartmentMap hL, he]

/-- Drop the unipotent factor of a translating element when the conjugated
cocharacter is in the chart apartment. -/
theorem KPLatticeAt.remove_unipotent
    {x : Bd.base.Apartment} {d u : rationalPoints C.G}
    {ν : cocharacterLattice Bd.base.S} {w : D.X →ₗ[ℤ] ℤ}
    (hl : C.KPLatticeAt Bd hP v x (d * u))
    (hu : u ∈ standardUnipotentPoints Bd.base.i ν ∅)
    (hw : C.InApartment
      ((CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso d).hom) w) :
    C.KPLatticeAt Bd hP v x d := by
  intro t
  let nuG := CommGroupScheme.groupHom ν ≫ Bd.base.i
  let c := Lie.finiteCoordinates C.G
  let p : RationalLie.Space C.G → Prop := fun X =>
    C.splitBound v t (GeometricLie.extend (SeparableClosure F) C.G (d • X)).val
  let q : RationalLie.Space C.G → Prop := fun X =>
    (GenericLie.equiv 𝒪[F] C.G).symm X ∈ (kpLieFiltration Bd hP).lieFiltrationReal x (t : ℝ)
  have hp : StableUnderWeightParts c nuG p := by
    intro n X hX
    have he : d • c.weightPart F nuG n X =
        c.weightPart F (nuG ≫ (C.G.innerIso d).hom) n (d • X) :=
      (c.weightPart_adjoint_innerIso nuG d n X).symm
    unfold p
    rw [he]
    exact hw.splitBound_weightPart c n (X := d • X) hX
  have hq : StableUnderWeightParts c nuG q := fun n X hX =>
    kpLieFiltration_weightPart Bd hP ν c x t n hX
  have hu' : u ∈ (Dynamic.unipotent nuG).carrier (Over.mk (𝟙 _)) := by
    rw [standardUnipotentPoints, standardUnipotent_empty_eq_dynamic Bd.base.i ν
      Bd.base.isConnectedReductive Bd.base.isMaximalSplitTorus] at hu
    exact hu
  have hiff : ∀ X, p X ↔ q (u⁻¹ • X) := by
    intro X
    unfold p q
    rw [hl t (d • X), ← genericEquiv_symm_smul, mul_inv_rev, mul_smul, inv_smul_smul]
  have h₁ : ∀ X, p X → q X := by
    refine graded_subset_of_unipotent c nuG
      (((Dynamic.unipotent nuG).carrier _).inv_mem hu') p q hp hq ?_ ?_ (fun X => (hiff X).mp)
    · unfold q
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro X Y hX hY
      unfold q
      rw [map_add]
      exact Submodule.add_mem _ hX hY
  have h₂ : ∀ X, q X → p X := by
    refine graded_subset_of_unipotent c nuG hu' q p hq hp ?_ ?_ ?_
    · change C.splitBound v t (lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F))
        (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G d) 0))
      rw [map_zero, map_zero]
      exact C.splitBound_zero v t
    · intro X Y hX hY
      change C.splitBound v t (lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F))
        (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G d) (X + Y)))
      rw [map_add, map_add]
      exact C.splitBound_add hX hY
    · intro X hX
      apply (hiff (u • X)).mpr
      rwa [inv_smul_smul]
  intro X
  have hX : p (d⁻¹ • X) ↔ q (d⁻¹ • X) := ⟨h₁ _, h₂ _⟩
  unfold p q at hX
  rwa [smul_inv_smul, genericEquiv_symm_smul] at hX

/-- If a chart position has a comparison with the Lie lattices at some
building point, one can use a fixed conjugator of the apartment torus for
its translating element. -/
theorem exists_kpLatticeAt_in_apartment
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible) {d : rationalPoints C.G}
    (hd : ∀ ν : cocharacterLattice Bd.base.S, ∃ w,
      C.InApartment ((CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso d).hom) w)
    (h : ∃ (x : Bd.base.Apartment) (g : rationalPoints C.G), C.KPLatticeAt Bd hP v x g) :
    ∃ x : Bd.base.Apartment, C.KPLatticeAt Bd hP v x d := by
  obtain ⟨x, g, hg⟩ := h
  have hT : IsSplitTorus Bd.base.S.toGrp := Bd.base.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, hν⟩ := hT.exists_genericCocharacter Bd.base.i
  obtain ⟨w, hw⟩ := hd ν
  obtain ⟨c, hc, hx⟩ :=
    hP.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement.exists_regularPoint_closure x
  have hC : AffineRootSystem.IsChamber Bd.base.affineRoots
      (AffineRootSystem.facet Bd.base.affineRoots c) := ⟨c, hc, rfl⟩
  obtain ⟨u, hu, n, p, hp, hfac⟩ :=
    iwasawaDecomposition F C.G Bd.base Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
      inferInstance hP _ ν hC hν (d⁻¹ * g)
  have hpx : p • Bd.base.apartmentMap x = Bd.base.apartmentMap x :=
    Bd.base.mem_fixer.1 (ParahoricBuildingData.parahoric_le_fixer_of_mem_facetClosure hP hx hp)
  have he : g • Bd.base.apartmentMap x = (d * u) • Bd.base.apartmentMap (n • x) := by
    have hg' : g = d * (u * (n : rationalPoints C.G) * p) := by
      rw [← hfac, mul_inv_cancel_left]
    rw [hg', mul_smul, mul_smul, hpx, mul_smul, Bd.base.normalizer_smul_apartmentMap, mul_smul]
  exact ⟨n • x, (hg.of_eq_smul_apartmentMap hL he).remove_unipotent hu hw⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
