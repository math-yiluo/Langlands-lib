import Langlands.Endoscopy.Real.RestrictedTrace
import Langlands.Endoscopy.Real.FiniteLocalCancellation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Cancellation with independently normalized auxiliary tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open Filter Topology RestrictedTrace

universe k u i j r s

namespace LocalFormPair

/-- Both evaluations agree and are nonzero on a single available test. -/
def HasMatchingTest (L : LocalFormPair.{r}) : Prop :=
  ∃ x : L.Test, L.twisted x = L.stable x ∧ L.stable x ≠ 0

variable {L : LocalFormPair.{r}}

theorem matchingTest_of_eq (he : L.twisted = L.stable) (hn : L.HasNonzeroTest) :
    L.HasMatchingTest := by
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, DFunLike.congr_fun he x, hx⟩

theorem UnitLine.matchingTest (he : L.UnitLine) : L.HasMatchingTest := by
  obtain ⟨x, h, h', _⟩ := he
  exact ⟨x, h.trans h'.symm, by rw [h']; exact one_ne_zero⟩

/-- A spherical line suffices where available. Elsewhere compare the two
    distributions and exhibit a twisted test on this very space. -/
theorem matchingTest_of_retained {U : Prop} (hu : U → L.UnitLine)
    (he : ¬U → L.twisted = L.stable) (hn : ¬U → L.HasTwistedTest) :
    L.HasMatchingTest := by
  by_cases h : U
  · exact (hu h).matchingTest
  · exact matchingTest_of_eq (he h) (by
      obtain ⟨x, hx⟩ := hn h
      exact ⟨x, by rwa [← he h]⟩)

/-- A coefficient computed on a finite linear combination of available tests. -/
theorem matchingTest_of_sum {ι : Type*} (b : Finset ι) (w : ι → ℂ) (f : ι → L.Test)
    {q : ℂ} (hq : q ≠ 0) (ht : ∑ i ∈ b, w i * L.twisted (f i) = q)
    (hs : ∑ i ∈ b, w i * L.stable (f i) = q) : L.HasMatchingTest := by
  refine ⟨∑ i ∈ b, w i • f i, ?_, ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul, ht, hs]
  · simpa only [map_sum, map_smul, smul_eq_mul, hs] using hq

/-- The joint range is closed even when the test space has no topology. -/
theorem matchingTest_of_limit {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → L.Test)
    {q : ℂ} (hq : q ≠ 0) (ht : Tendsto (fun i => L.twisted (f i)) l (𝓝 q))
    (hs : Tendsto (fun i => L.stable (f i)) l (𝓝 q)) : L.HasMatchingTest := by
  let p := L.twisted.prod L.stable
  have hc := (LinearMap.range p).closed_of_finiteDimensional
  have hm : (q, q) ∈ LinearMap.range p := hc.mem_of_tendsto (ht.prodMk_nhds hs)
    (Eventually.of_forall fun i => ⟨f i, rfl⟩)
  obtain ⟨x, hx⟩ := hm
  have h₁ : L.twisted x = q := congrArg Prod.fst hx
  have h₂ : L.stable x = q := congrArg Prod.snd hx
  exact ⟨x, h₁.trans h₂.symm, h₂ ▸ hq⟩

theorem HasMatchingTest.agree (h : L.HasMatchingTest) (hc : CrossRelation L) :
    L.twisted = L.stable := by
  obtain ⟨y, he, hn⟩ := h
  ext x
  apply mul_right_cancel₀ hn
  rw [hc x y, he, mul_comm]

theorem cross_of_smul {c : ℂ} (h : L.twisted = c • L.stable) : CrossRelation L := by
  intro x y
  simp only [h, LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_comm (L.stable y)]

end LocalFormPair

variable {A : Type i} {S : Type j} [Fintype A] [Fintype S] {F : LocalFormFamily.{r,s} A S}

/-- The auxiliary and finite factors may have unrelated normalizations. -/
theorem LocalFormFamily.cancelMatching (hp : F.ProductIdentity)
    (ha : ∀ a, (F.auxiliary a).HasMatchingTest) (hf : ∀ t, (F.finite t).HasMatchingTest) :
    F.distinguished.twisted = F.distinguished.stable := by
  choose y hey hny using ha
  choose z hez hnz using hf
  ext x
  have h := hp x y z
  simp only [hey, hez] at h
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => hny a)
    (mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun t _ => hnz t) h)

namespace RestrictedTrace

variable {P : Setting.{k,u}} {D : ComparisonData P} {T : PureTests D F}

omit [Fintype S] in
/-- Separation detects the twisted form at the distinguished place. -/
theorem PureTests.distinguished_nonzero (hc : D.Comparison) (ht : T.Separation) :
    F.distinguished.HasTwistedTest := by
  obtain ⟨v, hv, he⟩ := hc.separator
  obtain ⟨b, hb, _⟩ := ht v hv he
  exact ⟨b.x, left_ne_zero_of_mul hb⟩

/-- One restricted comparison suffices if every retained place other than the
    distinguished one supplies a matching test. -/
theorem PureTests.singleComparison (extract : ProductExtractionStatement.{k,u,i,j,r,s})
    (hc : D.Comparison) (hn : T.Normalized) (hf : T.Factorization) (ht : T.Separation)
    {c : ℂ} (hd : F.distinguished.twisted = c • F.distinguished.stable)
    (hx : ∀ a, CrossRelation (F.auxiliary a)) (ha : ∀ a, (F.auxiliary a).HasMatchingTest)
    (hz : ∀ t, (F.finite t).HasMatchingTest) :
    c = 1 ∧ F.RealFormsAgree ∧ F.distinguished.HasNonzeroTest := by
  have hp := extract D F T hc hn hf ht (LocalFormPair.cross_of_smul hd) hx
  have he := F.cancelMatching hp ha hz
  obtain ⟨x, h⟩ := distinguished_nonzero hc ht
  rw [he] at h
  refine ⟨?_, ⟨he, fun a => (ha a).agree (hx a)⟩, x, h⟩
  apply mul_right_cancel₀ h
  rw [one_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← hd, he]

end RestrictedTrace

end Langlands.Endoscopy.Real
