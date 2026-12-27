import Langlands.Stabilization.Ordinary.Spectral.MatrixTraces
import Langlands.Stabilization.Ordinary.Spectral.SeparatingScalars

/-! Uniqueness of coefficients tested by matrix traces of uniformly bounded size. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.MatrixTests

open ScalarLocalization MatrixInsertion

variable {X Y T : Type*} [MeasurableSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [AddCommGroup T] [Module ℂ T] (D : MatrixTests X T)

/-- Hypotheses on the trace functions and the carrier on which the
matrix images are full, nonzero and distinguishable by their kernels. -/
structure Carrier (μ : Measure X) (s : Set X) (p : Y → X) : Prop where
  measurable : MeasurableSet s
  conull : ∀ᵐ x ∂μ, x ∈ s
  cover : s ⊆ range p
  positive : ∀ x ∈ s, 0 < D.size x
  full : ∀ x ∈ s, Function.Surjective (D.op x)
  distinct : InjOn (fun x => LinearMap.ker (D.op x)) s
  adjoints : D.SelfAdjointTraces
  borel : ∀ f, Measurable (fun x => D.tr x f)
  bounded : ∀ f, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖D.tr x f‖ ≤ C
  continuous : ∀ f, Continuous (fun y => D.tr (p y) f)

def evaluation (N : ℕ) (x : X) : D.factors N →ₗ[ℂ] ℂ where
  toFun b := b.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {D} {μ : Measure X} {s : Set X} {p : Y → X} {N : ℕ}
    (H : D.Carrier μ s p)

namespace Carrier

def scalar (hn : 0 < N) (f : T) : Scalar μ (D.evaluation N) where
  value x := (D.tr x f).re
  measurable := Complex.continuous_re.measurable.comp (H.borel f)
  bounded := by
    obtain ⟨C,hC⟩ := H.bounded f
    exact ⟨C, hC.mono fun x hx => (Complex.abs_re_le_norm _).trans hx⟩
  acts := by
    intro b
    obtain ⟨g,hg⟩ := D.real_trace H.adjoints f
    refine ⟨⟨_, D.mul_trace_mem hn g b.property⟩, ae_of_all _ fun x => ?_⟩
    exact congrArg (· * b.val x) (hg x)

include H in
omit [SecondCountableTopology Y] in
theorem separation (hn : 0 < N) : Separation μ (D.evaluation N) s p := by
  refine ⟨H.measurable, H.conull, H.cover, ?_, ?_⟩
  · intro x _
    exact ⟨⟨1,D.one_mem hn⟩, continuous_const, one_ne_zero⟩
  · intro x hx y hy hne
    obtain ⟨f,hf,_⟩ := D.real_separates H.adjoints x y (H.full x hx) (H.full y hy)
      (fun he => hne (H.distinct hx hy he))
    exact ⟨H.scalar hn f, Complex.continuous_re.comp (H.continuous f), hf⟩

include H in
theorem detectors (hn : 0 < N) :
    ∃ b : ℕ → (Index N → T) × (Index N → T) × (Index N → T),
      ∀ x ∈ s, D.size x = N → ∃ i, D.alt (b i).1 (b i).2.1 (b i).2.2 x ≠ 0 := by
  let U (z : (Index N → T) × (Index N → T) × (Index N → T)) :=
    {y | D.alt z.1 z.2.1 z.2.2 (p y) ≠ 0}
  have ho (z) : IsOpen (U z) := by
    obtain ⟨g,hg⟩ := D.realize hn z.1 z.2.1 z.2.2
    have hc : Continuous (fun y => D.alt z.1 z.2.1 z.2.2 (p y)) :=
      (H.continuous g).congr fun y => hg (p y)
    exact isOpen_ne_fun hc continuous_const
  let R := {y | p y ∈ s ∧ D.size (p y) = N}
  have hc : R ⊆ ⋃ z, U z := by
    intro y hy
    obtain ⟨l,f,r,hf⟩ := D.detects_at (p y) hn hy.2 (H.full _ hy.1)
    exact mem_iUnion.mpr ⟨(l,f,r), show D.alt l f r (p y) ≠ 0 by rw [hf]; exact one_ne_zero⟩
  obtain ⟨b,hb⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover U ho hc
  refine ⟨b, fun x hx he => ?_⟩
  obtain ⟨y,rfl⟩ := H.cover hx
  exact mem_iUnion.mp (hb (show y ∈ R from ⟨hx,he⟩))

variable [StandardBorelSpace X] {a : X → ℂ}
    (hi : ∀ f, Integrable (fun x => a x * D.tr x f) μ)
    (he : ∀ f, ∫ x, a x * D.tr x f ∂μ = 0)

include H hi he

/-- Assuming the coefficient already vanishes at larger sizes, localize
its product with any one alternating trace of the current size. -/
theorem zero_alt (hn : 0 < N) (hl : ∀ᵐ x ∂μ, N < D.size x → a x = 0)
    (l f r : Index N → T) : ∀ᵐ x ∂μ, a x * D.alt l f r x = 0 := by
  let c x := a x * D.alt l f r x
  have hc (b : D.factors N) :
      ∃ g, (fun x => c x * D.evaluation N x b) =ᵐ[μ] fun x => a x * D.tr x g := by
    obtain ⟨g,hg⟩ := b.property l f r
    refine ⟨g, ?_⟩
    filter_upwards [hl] with x hx
    change a x * D.alt l f r x * b.val x = a x * D.tr x g
    rcases le_or_gt (D.size x) N with h | h
    · rw [hg x h, mul_assoc, mul_comm (b.val x)]
    · simp [hx h]
  let loc := (H.separation hn).generators.localization
  have hz : c =ᵐ[μ] (fun _ => 0) := by
    refine loc.separate ?_ ?_ ?_
    · intro b
      obtain ⟨g,hg⟩ := hc b
      exact (hi g).congr hg.symm
    · intro b
      simp
    · intro b
      obtain ⟨g,hg⟩ := hc b
      rw [integral_congr_ae hg, he g]
      simp
  exact hz

theorem descend (hn : 0 < N) (hl : ∀ᵐ x ∂μ, N < D.size x → a x = 0) :
    ∀ᵐ x ∂μ, N ≤ D.size x → a x = 0 := by
  obtain ⟨b,hb⟩ := H.detectors hn
  have hz := ae_all_iff.mpr fun i =>
    H.zero_alt hi he hn hl (b i).1 (b i).2.1 (b i).2.2
  filter_upwards [hl, H.conull, hz] with x hx hs hz'
  intro h
  rcases h.eq_or_lt with h | h
  · obtain ⟨i,hi'⟩ := hb x hs h.symm
    exact (mul_eq_zero.mp (hz' i)).resolve_right hi'
  · exact hx h

theorem unique_zero (bound : ∀ᵐ x ∂μ, D.size x ≤ N) : ∀ᵐ x ∂μ, a x = 0 := by
  suffices ∀ n : ℕ, (∀ᵐ x ∂μ, n < D.size x → a x = 0) → ∀ᵐ x ∂μ, a x = 0 by
    exact this N (bound.mono fun _ h hn => (h.not_gt hn).elim)
  intro n
  induction n with
  | zero =>
    intro h
    filter_upwards [H.conull, h] with x hx hz using hz (H.positive x hx)
  | succ n ih =>
    intro h
    exact ih (H.descend hi he (Nat.succ_pos n) h)

omit hi he in
theorem unique (bound : ∀ᵐ x ∂μ, D.size x ≤ N) {b : X → ℂ}
    (ha : ∀ f, Integrable (fun x => a x * D.tr x f) μ)
    (hb : ∀ f, Integrable (fun x => b x * D.tr x f) μ)
    (hab : ∀ f, ∫ x, a x * D.tr x f ∂μ = ∫ x, b x * D.tr x f ∂μ) :
    a =ᵐ[μ] b := by
  have hz : ∀ᵐ x ∂μ, a x - b x = 0 := by
    refine H.unique_zero (a := fun x => a x - b x) ?_ ?_ bound
    · intro f
      simp_rw [sub_mul]
      exact (ha f).sub (hb f)
    · intro f
      simp_rw [sub_mul]
      rw [integral_sub (ha f) (hb f), hab f, sub_self]
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

end Carrier
end Langlands.Stabilization.Ordinary.Spectral.MatrixTests
