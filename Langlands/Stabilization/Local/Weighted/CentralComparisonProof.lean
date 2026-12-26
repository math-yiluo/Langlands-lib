import Langlands.Stabilization.Local.Weighted.CentralComparisonStatement
import Langlands.Stabilization.Local.Weighted.EquisingularComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.CoefficientLawsProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof

/-! # Separation after cancellation of the intermediate and nonmaximal terms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace CentralComparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- On each admissible domain generic equality cancels the two original functions. -/
private theorem cancel {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {d : Torus F I → ℝ} (hd : IsRadius d) {u v g h : Torus F I → ℂ}
    (he : GenericEq S u v) (hu : Equivalent S d u g) (hv : Equivalent S d v h) :
    Equivalent S d (g - h) 0 := by
  obtain ⟨r, hr, hs⟩ := hu.symm.add hd hv
  refine ⟨r, hr, fun c hc => ?_⟩
  obtain ⟨B, hB, hb⟩ := hs c hc
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb, he] with a ha ha' hdom
  have huv := ha' (by
    intro α hα heq
    have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hd.1 a)) (hdom α hα)
    simp [heq] at hpos)
  have hdiff : ((g + v) - (u + h)) a = ((g - h) - 0) a := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, huv]
    abel
  rw [← hdiff]
  exact ha hdom

variable [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M} {O : Set (rationalPoints M.G)}
  {t : LocalTriplet X} {P : ComparisonDomain} {C : ComparisonInputs t L}
  {laws : DescentLaws.{0}} {v : sourceOver M O}

private theorem separate (A : CentralChart L O) (f : X.tests.Q)
    (ρ σ : A.Coefficients laws)
    (hl : ∀ J ∈ classes A.S A.n, J ≠ A.greatest → ρ J = σ J)
    (x y : ℂ) (b : Germ (atOne F A.I) ℂ) (g h : Torus F A.I → ℂ)
    (hg : germ F A.I g = germ F A.I (fun _ => x) + b + ∑ J ∈ classes A.S A.n, A.term ρ f J)
    (hh : germ F A.I h = germ F A.I (fun _ => y) + b + ∑ J ∈ classes A.S A.n, A.term σ f J)
    (he : Equivalent A.S A.d (g - h) 0) :
    A.term ρ f A.greatest = A.term σ f A.greatest ∧ y = x := by
  classical
  have hs : (∑ J ∈ (classes A.S A.n).erase A.greatest, A.term ρ f J) =
      ∑ J ∈ (classes A.S A.n).erase A.greatest, A.term σ f J := by
    refine Finset.sum_congr rfl ?_
    intro J hJ
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hJ
    unfold CentralChart.term
    rw [hl J hmem hne]
  let k : Torus F A.I → ℂ := (g - h) + (fun _ => y - x)
  have hk : germ F A.I k = A.term ρ f A.greatest - A.term σ f A.greatest := by
    have const : (fun _ : Torus F A.I => y - x) = (fun _ => y) - (fun _ => x) := rfl
    unfold k
    rw [map_add, map_sub, const, map_sub, hg, hh,
      ← Finset.sum_erase_add _ (A.term ρ f) A.member,
      ← Finset.sum_erase_add _ (A.term σ f) A.member, hs]
    abel
  have hmem : germ F A.I k ∈ U F A.S A.n A.greatest := by
    rw [hk]
    exact Submodule.sub_mem _ (testCoefficient _ _ (ρ _) f).property
      (testCoefficient _ _ (σ _) f).property
  have he' : Equivalent A.S A.d k (fun _ => y - x) := by
    unfold Equivalent at he ⊢
    rw [sub_zero] at he
    unfold k
    rw [add_sub_cancel_right]
    exact he
  obtain ⟨hk', hconst⟩ := classSeparation F A.I A.S A.nonzero A.d A.radius A.bound
    A.n A.positive A.greatest A.member k hmem (y - x) he'
  exact ⟨sub_eq_zero.mp (hk.symm.trans hk'), sub_eq_zero.mp hconst⟩

private theorem on_support
    (hex : EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral})
    (hreg : EndoscopicWeightedIdentityRegular C) :
    ∀ T ∈ equisingularSupport L, C.E.integral C.stable T = C.invariant.integral T := by
  have hle : equisingularSupport L ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
    refine iSup_le fun O => iSup_le fun ho => ?_
    have hm := ((equisingularComparisonLaws L).2.2 t).1 C hex hreg O ho
    intro T hT
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      ((((sourceStabilityLaws M X).2.2 _ _).1 _).mp hm T hT))
  intro T hT
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hT))

private theorem compare_test (D : CentralPair P C laws v)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hs : ∀ T ∈ equisingularSupport L, C.E.integral C.stable T = C.invariant.integral T)
    (f : X.tests.Q) :
    D.chart.term D.ρ f D.chart.greatest = D.chart.term D.σ f D.chart.greatest ∧
    C.E.integral C.stable v.val f = C.invariant.integral v.val f := by
  obtain ⟨g, hu, hg⟩ := D.ordinary f
  obtain ⟨h, hw, hh⟩ := D.endoscopic f
  have he : GenericEq D.chart.S (fun a => C.invariant.integral (D.chart.translated v a) f)
      (fun a => C.E.integral C.stable (D.chart.translated v a) f) := by
    filter_upwards [D.chart.generic] with a ha hgen
    have ht : D.chart.translated v a ∈ equisingularSupport L :=
      ha hgen (CentralTranslation.source_mem (D.chart.measures a) v.property)
    exact DFunLike.congr_fun (hs _ ht).symm f
  have hmid (m : MiddleTerm P t L D.chart.I) :
      (fun a => m.rows.E.integral m.rows.stable (m.coefficient a).val f) =
        fun a => m.rows.invariant.integral (m.coefficient a).val f := by
    funext a
    have hm := ih.2 m.levi.upper m.larger m.rows m.selected
    exact DFunLike.congr_fun ((((sourceStabilityLaws m.levi.Y X).2.2 _ _).1 _).mp hm
      _ (m.coefficient a).property) f
  simp only [hmid] at hh
  exact separate D.chart f D.ρ D.σ D.lower _ _ _ g h hg hh (cancel D.chart.radius he hu hw)

private theorem compare_pair (D : CentralPair P C laws v)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hs : ∀ T ∈ equisingularSupport L, C.E.integral C.stable T = C.invariant.integral T) :
    (∀ J ∈ classes D.chart.S D.chart.n, D.ρ J = D.σ J) ∧
      C.E.integral C.stable v.val = C.invariant.integral v.val := by
  have ht := compare_test D ih hs
  refine ⟨?_, LinearMap.ext fun f => (ht f).2⟩
  intro J hJ
  by_cases hj : J = D.chart.greatest
  · subst J
    have := U_finite F D.chart.S D.chart.n D.chart.greatest
    apply testInjection _ _ _ (CentralChart.restriction L O laws)
    exact LinearMap.ext fun f => Subtype.ext (ht f).1
  · exact D.lower J hJ hj

end CentralComparison

open CentralComparison in
theorem centralComparisonLaws : CentralComparisonLaws := by
  intro F _ _ _ _ _ X M t L C P laws ih hex hreg
  have hs := on_support hex hreg
  refine ⟨fun _ _ D => compare_pair D ih hs, ?_⟩
  intro hspan
  apply (((sourceStabilityLaws M X).2.2 _ _).1 _).mpr
  have hle : sourceGeom M ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
    apply hspan.trans
    rw [Submodule.span_le]
    rintro _ ⟨O, v, rfl, ⟨D⟩⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (compare_pair D ih hs).2)
  intro T hT
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hT))

end Langlands.Stabilization.Local.Weighted
