import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermExpansion

/-! # Uniformity of the nilpotent germ expansion along nearby rays -/

open Filter Set
open scoped Topology

namespace Langlands.HarmonicAnalysis.UnitConjugation

variable {F A P : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [TopologicalSpace P]

/-- A dilation family along the ray through `x`: the distribution at level `k` is invariant
under conjugation by the units and annihilates every test vanishing on the closure of the
conjugacy orbit of `(t ^ 2) ^ k • x` (membership in `invariantSupportedIn` of that singleton),
and each level is the previous one precomposed with dilation by `t⁻¹ ^ 2`. -/
def IsNilpotentDilationFamily (t : Fˣ) (x : A) (R : ℕ → Distribution A) : Prop :=
  (∀ k, R k ∈ invariantSupportedIn {((t : F) ^ 2) ^ k • x}) ∧
    ∀ k f, R (k + 1) f = R k (scalarDilation (t⁻¹ ^ 2) f)

/-- Local constancy of the regular distributions on individual tests becomes uniform
along all sufficiently late dilations of one test. The germ expansion reduces the
comparison to finitely many dual tests at one level, and the scaled dual tests propagate
it to all later levels. -/
theorem eventually_uniform_nilpotentGermDilation
    (hG : NilpotentGermExpansionStatement F A)
    (t : Fˣ) (ht : ‖(t : F)‖ < 1) (x : P → A) (hx : Continuous x)
    (R : P → ℕ → Distribution A) (hRfam : ∀ p, IsNilpotentDilationFamily t (x p) (R p))
    (p₀ : P)
    (hloc : ∀ k (f : SchwartzBruhat A), ∀ᶠ p in 𝓝 p₀, R p k f = R p₀ k f)
    (f : SchwartzBruhat A) :
    ∃ N : ℕ, ∀ᶠ p in 𝓝 p₀, ∀ k ≥ N, R p k f = R p₀ k f := by
  classical
  have hR : ∀ p k, R p k ∈ invariantSupportedIn {((t : F) ^ 2) ^ k • x p} :=
    fun p => (hRfam p).1
  have hscale : ∀ p k f, R p (k + 1) f = R p k (scalarDilation (t⁻¹ ^ 2) f) :=
    fun p => (hRfam p).2
  let χ := leftRegularCoefficients F (R := A)
  let s (k : ℕ) := ((t : F) ^ 2) ^ k
  have hs : Tendsto s atTop (𝓝 0) := by
    have ht2 : ‖(t : F) ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht2
  have hχ : χ (0 : A) = 0 :=
    (leftRegularCoefficients_eq_zero_iff _).mpr ⟨1, by simp⟩
  obtain ⟨n, L, e, _, _, hExp⟩ := hG
  obtain ⟨W, hW, hW0, hWexp⟩ := hExp f
  choose V hV hV0 hVexp using fun i => hExp (scalarDilation (t⁻¹ ^ 2) (e i))
  let U := W ∩ ⋂ i, V i
  have hUo : IsOpen U := hW.inter (isOpen_iInter_of_finite hV)
  have hU0 : (0 : Fin (Module.finrank F A) → F) ∈ U := ⟨hW0, mem_iInter.mpr hV0⟩
  let g (z : F × P) := χ (z.1 • x z.2)
  have hcont : Continuous g :=
    continuous_leftRegularCoefficients.comp (continuous_fst.smul (hx.comp continuous_snd))
  have hg0 : g (0, p₀) = 0 := (congrArg χ (zero_smul F (x p₀))).trans hχ
  have hT : Tendsto g (𝓝 ((0 : F), p₀)) (𝓝 (g (0, p₀))) := hcont.continuousAt
  have hT0 : Tendsto g (𝓝 ((0 : F), p₀)) (𝓝 0) := hg0 ▸ hT
  have hU_nhds : U ∈ 𝓝 (0 : Fin (Module.finrank F A) → F) := hUo.mem_nhds hU0
  have hprod : g ⁻¹' U ∈ 𝓝 ((0 : F), p₀) :=
    Tendsto.eventually_mem (f := g) (s := U) hT0 hU_nhds
  rw [nhds_prod_eq] at hprod
  obtain ⟨S, hS, Q, hQ, hSQ⟩ := mem_prod_iff.mp hprod
  have hsS : ∀ᶠ k in atTop, s k ∈ S := Tendsto.eventually_mem (f := s) (s := S) hs hS
  obtain ⟨N, hN⟩ := (eventually_atTop (p := fun k : ℕ => s k ∈ S)).mp hsS
  have hQ0 : p₀ ∈ Q := mem_of_mem_nhds (s := Q) hQ
  have hsmall (p : P) (hp : p ∈ Q) (k : ℕ) (hk : k ≥ N) : χ (s k • x p) ∈ U := by
    change (s k, p) ∈ g ⁻¹' U
    exact hSQ (show (s k, p) ∈ S ×ˢ Q from ⟨hN k hk, hp⟩)
  have hsupport (p : P) (k : ℕ) {W : Set (Fin (Module.finrank F A) → F)}
      (hp : χ (s k • x p) ∈ W) : R p k ∈ invariantSupportedIn (χ ⁻¹' W) :=
    invariantSupportedIn_mono
      (show ({s k • x p} : Set A) ⊆ χ ⁻¹' W from singleton_subset_iff.mpr hp) (hR p k)
  have hdual (p : P) (hp : p ∈ Q) (k : ℕ) (hk : k ≥ N) (i : Fin n) :
      R p (k + 1) (e i) = ∑ j, L j (scalarDilation (t⁻¹ ^ 2) (e i)) * R p k (e j) := by
    rw [hscale]
    exact hVexp i _ (hsupport p k (mem_iInter.mp (hsmall p hp k hk).2 i))
  have hinit : ∀ᶠ p in 𝓝 p₀, ∀ i, R p N (e i) = R p₀ N (e i) := by
    have h := (eventually_all_finite (l := 𝓝 p₀)
      (I := (univ : Set (Fin n))) (p := fun i p => R p N (e i) = R p₀ N (e i)) finite_univ).mpr
      (fun i _ => hloc N (e i))
    exact h.mono fun p hp i => hp i (Set.mem_univ _)
  refine ⟨N, ?_⟩
  filter_upwards [hQ, hinit] with p hp hpN
  have heq (k : ℕ) (hk : k ≥ N) : ∀ i, R p k (e i) = R p₀ k (e i) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simpa only [Nat.add_zero] using hpN
    | succ m ih =>
      intro i
      have hNm : N + m ≥ N := Nat.le_add_right _ _
      rw [Nat.add_succ, hdual p hp (N + m) hNm, hdual p₀ hQ0 (N + m) hNm]
      exact Finset.sum_congr rfl fun j _ => by rw [ih hNm j]
  intro k hk
  rw [hWexp _ (hsupport p k (hsmall p hp k hk).1),
    hWexp _ (hsupport p₀ k (hsmall p₀ hQ0 k hk).1)]
  exact Finset.sum_congr rfl fun i _ => by rw [heq k hk i]

end Langlands.HarmonicAnalysis.UnitConjugation
