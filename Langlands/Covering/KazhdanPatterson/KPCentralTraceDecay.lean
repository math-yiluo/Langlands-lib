import Langlands.Covering.KazhdanPatterson.KPDetectedTraceDecay
import Langlands.Covering.KazhdanPatterson.KPJacquetCentralTranslate

/-! # Decay of individual central translates from a sum of local values -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands Filter
open scoped _root_.Topology Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {ι : Type}

/-- The set `S` detects nonempty sums of irreducible subquotient characters,
including sums with repeated terms. -/
def DetectsSubquotientSums (μ : Measure G) [μ.IsHaarMeasure] (S : Set G)
    (J : ι → SmoothRep.{0, 0, 0} ℂ G) : Prop :=
  ∀ (I : Type) (A : I → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (A i).IsAdmissible),
    (∀ i, (A i).IsIrreducible) → (∀ i, ∃ j, (A i).IsSubquotient (J j)) →
    ∀ s : Finset I, s.Nonempty → ∃ x ∈ S, ∃ b : ℂ, b ≠ 0 ∧
      HasLocalValue μ (∑ i ∈ s, Character.distribution μ (A i).representation (ha i)) x b

/-- Central translation of the total character decays pointwise on `S`.
The values are only required for a tail that may depend on the point. -/
def HasCentralValueDecay (μ : Measure G) [μ.IsHaarMeasure] (S : Set G) (z : G)
    [Fintype ι] (J : ι → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (J i).IsAdmissible) : Prop :=
  ∀ x ∈ S, ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
    HasLocalValue μ (∑ i, Character.distribution μ (J i).representation (ha i)) (z ^ k * x) (v k)

set_option maxHeartbeats 1000000 in
theorem kpCentralTraceDecay (μ : Measure G) [μ.IsHaarMeasure] (S : Set G) (z : Subgroup.center G)
    [Fintype ι] (J : ι → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (J i).IsAdmissible)
    (hl : ∀ i, (J i).HasFiniteLength) (hd : DetectsSubquotientSums μ S J)
    (hv : HasCentralValueDecay μ S z.val J ha) (i : ι) (f : SchwartzBruhat G) :
    Tendsto (fun k : ℕ => Character.distribution μ (J i).representation (ha i)
      (Hecke.TestFunction.leftTranslate (z.val ^ k) f)) atTop (𝓝 0) := by
  choose r A hA hir hsub hsum using fun j =>
    Character.exists_irreducible_subquotients_distribution_sum (J j) (ha j) (hl j)
  let I := Σ j : ι, Fin (r j)
  let B (p : I) := A p.1 p.2
  have hB (p : I) : (B p).IsAdmissible := hA p.1 p.2
  have hi (p : I) : (B p).IsIrreducible := hir p.1 p.2
  choose χ hχ using fun p => (admissibleSchur_centralCharacter
    (B p).representation (hB p) (hi p)).exists
  let u (p : I) := (χ p z : ℂ)
  let T (p : I) := Character.distribution μ (B p).representation (hB p)
  have he (p : I) (k : ℕ) (g : SchwartzBruhat G) :
      T p (Hecke.TestFunction.leftTranslate (z.val ^ k) g) = u p ^ k * T p g := by
    apply BaseChange.distribution_leftTranslate_of_scalar
    intro w
    have H := (hχ p).2 (z ^ k) w
    rw [map_pow] at H
    simpa [u] using H
  have htot : (∑ j, Character.distribution μ (J j).representation (ha j)) = ∑ p : I, T p := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => hsum j μ
  have hu (p : I) : ‖u p‖ < 1 := by
    obtain ⟨x, hx, b, hb, hd'⟩ := hd I B hB hi (fun q => ⟨q.1, hsub q.1 q.2⟩)
      (Finset.univ.filter fun q => u q = u p) ⟨p, by simp⟩
    obtain ⟨v, hlim, htail⟩ := hv x hx
    refine kpDetectedTraceDecay u T p x b hb hd' v hlim ?_
    filter_upwards [htail] with k hk
    rw [htot] at hk
    obtain ⟨U, hU, hxU, hval⟩ := hk
    refine ⟨(fun y => z.val ^ k * y) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id),
      hxU, fun g hg => ?_⟩
    let t := Hecke.TestFunction.leftTranslate (z.val ^ k) g
    have ht : Function.support (t : G → ℂ) ⊆ U := by
      intro y hy
      have hy' : z.val ^ k * ((z.val ^ k)⁻¹ * y) ∈ U := hg
        (show (z.val ^ k)⁻¹ * y ∈ Function.support (g : G → ℂ) from hy)
      simpa using hy'
    have h := hval t ht
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simpa only [LinearMap.sum_apply, t, he, Hecke.TestFunction.leftTranslate_apply,
      integral_mul_left_eq_self] using h
  have ht (j : Fin (r i)) : Tendsto (fun k : ℕ =>
      T ⟨i, j⟩ (Hecke.TestFunction.leftTranslate (z.val ^ k) f)) atTop (𝓝 0) := by
    simp only [he]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (hu ⟨i, j⟩)).mul_const (T ⟨i, j⟩ f)
  simp only [hsum i μ, LinearMap.sum_apply]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht j)

def KPCentralTraceDecayStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (S : Set G) (z : Subgroup.center G) (ι : Type) [Fintype ι]
    (J : ι → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (J i).IsAdmissible),
    (∀ i, (J i).HasFiniteLength) → DetectsSubquotientSums μ S J →
    HasCentralValueDecay μ S z.val J ha → ∀ (i : ι) (f : SchwartzBruhat G),
    Tendsto (fun k : ℕ => Character.distribution μ (J i).representation (ha i)
      (Hecke.TestFunction.leftTranslate (z.val ^ k) f)) atTop (𝓝 0)

theorem kpCentralTraceDecay_proof : KPCentralTraceDecayStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ S z ι _
  exact kpCentralTraceDecay μ S z

end Langlands.KazhdanPatterson
