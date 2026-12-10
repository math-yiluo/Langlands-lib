import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicCechTopology
import Langlands.Cohomology.SiteCech.FiniteOpenCoverRefinement

/-! # Restriction between quotient Čech complexes -/

open AlgebraicGeometry CategoryTheory Filter Opposite Set Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold Langlands.Cohomology.SiteCech

noncomputable section

namespace Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionFamily

variable {Y : Over (Spec (.of ℂ))}
  {F : SheafOfModules.{0} (complexHolomorphicRings Y)}
  (G : ComplexHolomorphicSectionFamily F)
  {k : ℕ} (U V : Fin k → Opens (complexPoints Y))
  (hU : ∀ x : complexPoints Y, ∃ i, x ∈ U i)
  (hV : ∀ x : complexPoints Y, ∃ i, x ∈ V i)
  (hUV : ∀ i, U i ≤ V i)
  (hGU : G.CechSurjective U hU) (hGV : G.CechSurjective V hV)

set_option hygiene false in
local notation "Pᵤ" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "Pᵥ" => finiteOpenCoverCechPresentation V hV
set_option hygiene false in
local notation "B" => Functor.obj (complexAnalyticModuleToComplexSheaf Y) F
set_option hygiene false in
local notation "ρ" => NatTrans.app (finiteOpenCoverCochainsRestriction U V hU hV hUV ℂ) B

/-- Transport a same-index refinement map to the quotient presentations. -/
def cechRestriction : G.cechComplex V hV hGV ⟶ G.cechComplex U hU hGU :=
  (G.cechComplexIso V hV hGV).hom ≫ ρ ≫ (G.cechComplexIso U hU hGU).inv

/-- At a fixed tuple, the transported refinement is restriction on the corresponding quotient. -/
theorem cechRestriction_apply (n : ℕ) (x : G.CechTerm V hV n) (i : Fin ((Pᵤ).size n)) :
    ((G.cechRestriction U V hU hV hUV hGU hGV).f n x : G.CechTerm U hU n) i =
      G.restrict (leOfHom (openTupleRefinement U V hU hV hUV n i)) (x i) := by
  let e := complexHolomorphicSectionQuotientEquiv (Y := Y) (U := (Pᵤ).index n i)
    F (G.sections ((Pᵤ).index n i)) (hGU n i)
  let x' := G.cechTermEquiv V hV hGV n x
  let y := (G.cechTermEquiv U hU hGU n).symm ((ρ).f n x')
  apply e.injective
  change e (y i) = _
  calc
    _ = finiteOpenCoverCochainTermEquiv U hU ℂ B n ((ρ).f n x') i :=
      (G.cechTermEquiv_apply U hU hGU n y i).symm.trans
        (congrArg (fun z => finiteOpenCoverCochainTermEquiv U hU ℂ B n z i)
          ((G.cechTermEquiv U hU hGU n).apply_symm_apply ((ρ).f n x')))
    _ = _ := by
      refine (finiteOpenCoverCochainTermEquiv_restriction U V hU hV hUV ℂ B n x' i).trans ?_
      change (B).obj.map (openTupleRefinement U V hU hV hUV n i).op
        (finiteOpenCoverCochainTermEquiv V hV ℂ B n (G.cechTermEquiv V hV hGV n x) i) = _
      erw [G.cechTermEquiv_apply V hV hGV n x i]
      exact (complexHolomorphicSectionQuotientEquiv_restriction (Y := Y) F
        (leOfHom (openTupleRefinement U V hU hV hUV n i))
        _ _ _ _ (hGV n i) (hGU n i) _).symm

private theorem isCompactOperator_pi_of_finite {ι E : Type*} [Finite ι] [Zero E]
    [TopologicalSpace E] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    (f : ∀ i, E → M i) (h : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun x i => f i x) := by
  choose K hK hf using h
  exact ⟨{x | ∀ i, x i ∈ K i}, isCompact_pi_infinite hK, eventually_all.mpr hf⟩

/-- Relatively compact inclusions of the intersections give a compact refinement map. -/
theorem isCompactOperator_cechRestriction (n : ℕ) {d : Fin ((Pᵤ).size n) → ℕ}
    (c : ∀ i, PointChart Y (d i))
    (hchart : ∀ i, ((Pᵥ).index n i : Set (complexPoints Y)) ⊆ (complexPointChart (c i)).source)
    (hK : ∀ i, IsCompact (closure ((Pᵤ).index n i : Set (complexPoints Y))))
    (hKV : ∀ i, closure ((Pᵤ).index n i : Set (complexPoints Y)) ⊆
      ((Pᵥ).index n i : Set (complexPoints Y))) :
    @IsCompactOperator (G.CechTerm V hV n) (G.CechTerm U hU n) _ _ _
      (fun x => (G.cechRestriction U V hU hV hUV hGU hGV).f n x) := by
  have hr : (fun x : G.CechTerm V hV n =>
      ((G.cechRestriction U V hU hV hUV hGU hGV).f n x : G.CechTerm U hU n)) =
      (fun x i => G.restrict (leOfHom (openTupleRefinement U V hU hV hUV n i)) (x i)) :=
    funext fun x => funext (G.cechRestriction_apply U V hU hV hUV hGU hGV n x)
  rw [hr]
  refine isCompactOperator_pi_of_finite _ fun i => ?_
  let h := leOfHom (openTupleRefinement U V hU hV hUV n i)
  obtain ⟨K, hc, hmem⟩ := isCompactOperator_complexHolomorphicSectionQuotientRestriction
    (Y := Y) F (c i) (hchart i) h (hK i) (hKV i) (G.embed h) (G.sections ((Pᵥ).index n i))
    (G.sections ((Pᵤ).index n i)) (G.sections_embed h)
  refine ⟨K, hc, ?_⟩
  have hp := (continuous_apply
    (A := fun j : Fin ((Pᵥ).size n) => G.Quotient ((Pᵥ).index n j)) i).tendsto 0
  exact hp hmem

private theorem isIso_homologyMap_conjugate
    {C D C' D' : CochainComplex (ModuleCat ℂ) ℕ} (e : C' ≅ C) (f : C ⟶ D) (e' : D' ≅ D)
    (n : ℕ) (h : IsIso (HomologicalComplex.homologyMap f n)) :
    IsIso (HomologicalComplex.homologyMap (e.hom ≫ f ≫ e'.inv) n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
  let : IsIso (H.map f) := h
  change IsIso (H.map (e.hom ≫ f ≫ e'.inv))
  rw [H.map_comp, H.map_comp]
  infer_instance

private theorem isIso_homologyMap_refinement (n : ℕ)
    (hVacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains V hV ℂ) B)
    (hUacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains U hU ℂ) B) :
    IsIso (HomologicalComplex.homologyMap ρ n) := by
  have hRefinement := finiteOpenCoverRefinement U V hU hV hUV ℂ
  unfold FiniteOpenCoverRefinementStatement at hRefinement
  exact hRefinement B hVacyclic hUacyclic n

/-- Acyclicity for both covers makes the quotient refinement an isomorphism on homology. -/
theorem isIso_homologyMap_cechRestriction (n : ℕ)
    (hVacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains V hV ℂ) B)
    (hUacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains U hU ℂ) B) :
    IsIso (HomologicalComplex.homologyMap (G.cechRestriction U V hU hV hUV hGU hGV) n) :=
  isIso_homologyMap_conjugate (G.cechComplexIso V hV hGV) ρ (G.cechComplexIso U hU hGU) n
    (isIso_homologyMap_refinement U V hU hV hUV n hVacyclic hUacyclic)

end Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionFamily
