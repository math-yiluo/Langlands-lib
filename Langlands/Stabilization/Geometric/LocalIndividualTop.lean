import Langlands.Stabilization.Geometric.LocalOrdinaryRows
import Langlands.Stabilization.Geometric.LocalMatchingGerms

/-! # Vanishing of the individual top sum by comparison at the norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {t : LocalTriplet X} {L : SourceLevi X M} {V : StableSpace k}

theorem MatchingLevi.vanish_of_near {e : LocalWeightedDatum M (WeilAt k)}
    {A : TargetLevi V e.Y} (N : MatchingLevi L e A) (D : AuxiliaryCentre e.Y)
    (v : Regular e.Y.φ → ℂ)
    (cont : ∀ᶠ r in D.common A, ContinuousWithinAt v A.W.up.regular r)
    (h : ∀ᶠ r in N.near D, v r = 0) : ∀ᶠ r in D.common A, v r = 0 := by
  have hs := eventually_inf_principal.mp h
  rw [regularNear_singleton] at hs
  obtain ⟨U, hU, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp hs)
  have hu : ∀ᶠ r in D.common A, D.index r ∈ U := by
    apply Eventually.filter_mono inf_le_left
    rw [regularNear_singleton]
    exact (eventually_mem_set.mpr (ho.mem_nhds hc)).comap D.index
  have hi : Continuous (fun p : Regular e.Y.φ => D.index p) :=
    D.fibres.Q.continuous.comp (e.Y.E.continuous_project.comp continuous_subtype_val)
  have hsub : N.points ⊆ A.W.up.regular := fun _ h => h.2.choose
  filter_upwards [hu, cont] with r hr hcont
  let r' : Regular e.Y.φ := r
  have : (𝓝[N.points] r').NeBot := mem_closure_iff_nhdsWithin_neBot.mp (N.dense r')
  have ht : Tendsto v (𝓝[N.points] r') (𝓝 (v r')) :=
    Tendsto.mono_left (show Tendsto v (𝓝[A.W.up.regular] r') (𝓝 (v r')) from hcont)
      (nhdsWithin_mono r' hsub)
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((ho.preimage hi).mem_nhds hr),
    self_mem_nhdsWithin] with p hp hp'
  exact hU hp p rfl hp'

variable {P : ComparisonDomain} {Q : GermPairDomain}
  {C : ComparisonInputs t L} {i : C.E.Idx} {A : TargetLevi V (C.E.levi i).Y}
  {D : AuxiliaryCentre (C.E.levi i).Y}
  {K J : Type} [Fintype K] [Fintype J]
  {a : K → IndividualGermTerm P t L (C.E.levi i).Y}
  {b : J → Dist X.tests} {h : Regular (C.E.levi i).Y.φ → J → ℂ}

/-- The entire ambient contribution in (3.5), allowing dependencies
among the extended distributions when restricted to source tests. -/
def individualTop {R : Type} (b : J → Dist X.tests) (h : R → J → ℂ)
    (r : R) : Dist X.tests := ∑ j, h r j • b j

theorem IndividualExpansion.top_iff (exp : IndividualExpansion C i A D a b h)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (f : X.tests.Q) :
    (∀ᶠ r in D.common A, individualTop b h r f = 0) ↔
      ∀ᶠ r in D.common A, individualDifference C i ((C.E.levi i).Y.tests.eval r) f =
        individualDifference C i (D.projection ((C.E.levi i).Y.tests.eval r)) f := by
  have he := exp f
  simp only [individualMiddle_eq_zero a ih, LinearMap.zero_apply, add_zero] at he
  constructor
  · intro ht
    filter_upwards [ht, he] with r hr hr'
    simp only [individualTop, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hr
    rw [hr', hr, zero_add]
  · intro ht
    filter_upwards [ht, he] with r hr hr'
    simp only [individualTop, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_right_cancel (hr'.symm.trans (hr.trans (zero_add _).symm))

variable (N : MatchingLevi L (C.E.levi i) A) (U : GermCentre M)
  (n : TransferParameters (C.E.levi i) U.param D.fibres) (hn : n.norm D.c = U.c)
  {W : GermCentre X} {R : Type} [Fintype R] {m : R → GermPairTerm P Q t L U}
  {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}
  (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
  (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
  (reg : RegularEquisingularStatement)
  (exp : IndividualExpansion C i A D a b h)
  (cont : ∀ j, ∀ᶠ r in D.common A,
    ContinuousWithinAt (fun p : Regular (C.E.levi i).Y.φ => h p j) A.W.up.regular r)

include N hn ih dev reg exp cont

theorem IndividualExpansion.top_of_comparison (hp : PairedGermExpansion C W m gE g)
    (f : X.tests.Q) (top : SourceTopTerms Q t L U W gE g f) :
    ∀ᶠ r in D.common A, individualTop b h r f = 0 := by
  apply N.vanish_of_near D
  · filter_upwards [eventually_all.mpr cont] with r hr
    simp only [individualTop, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact tendsto_finsetSum Finset.univ fun j _ => (hr j).tendsto.mul_const (b j f)
  · have hl : N.near D ≤ D.common A :=
      inf_le_inf_left _ (principal_mono.mpr fun _ h => h.2.choose)
    have he := N.individual_shalika D U n hn ih (prior_germs_of_comparison ih.1 dev)
      ((reg k X M L).2 U) hp f top
    filter_upwards [he, (exp f).filter_mono hl] with r hr hr'
    simp only [individualMiddle_eq_zero a ih, LinearMap.zero_apply, add_zero] at hr'
    simp only [individualTop, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_right_cancel (hr'.symm.trans (hr.trans (zero_add _).symm))

/-- A common supported germ after noncentral descent gives cancellation
on every compact input. -/
theorem IndividualExpansion.top_of_common (hp : PairedGermExpansion C W m g g)
    (f : X.tests.Q) : ∀ᶠ r in D.common A, individualTop b h r f = 0 :=
  exp.top_of_comparison N U n hn ih dev reg cont hp f (OrdinaryGermRows.common hp f)

variable {Z I : Type} [Fintype I] (T : TranslatedUnipotent X Z I) (z : Z)

/-- At a central class, compare only the elliptic coordinates. The
translated parabolic coordinates are killed by the test. -/
theorem IndividualExpansion.top_of_central (hp : PairedGermExpansion C (T.centre z) m gE g)
    (hell : ∀ j ∉ T.par, ∀ᶠ p in sourceRegularNear L U,
      regularCoord (T.supportBasis z) hp.1.1 p j = regularCoord (T.supportBasis z) hp.2.1 p j)
    {f : X.tests.Q} (hf : f ∈ T.zeroSpace LinearMap.id) :
    ∀ᶠ r in D.common A, individualTop b h r f = 0 :=
  exp.top_of_comparison N U n hn ih dev reg cont hp f
    (T.ordinaryCentral LinearMap.id z hp.1.1 hp.2.1 hell hf)

end Langlands.Stabilization.Geometric
