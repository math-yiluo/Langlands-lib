import Langlands.Representation.RealReductive.SchmidCartanWallMatching
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform estimates for local exponential sums on a Cartan chamber -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Classical Topology

namespace Langlands.RealReductive

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coefficient at one distinct exponent of a finite expansion with possible repetitions. -/
def cartanGroupedCoefficient (L : J → V →ₗ[ℝ] ℂ) (c : J → ℂ) (ℓ : V →ₗ[ℝ] ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => L j = ℓ), c j

variable (L : J → V →ₗ[ℝ] ℂ) (f : V → ℂ)

private theorem grouped_eq_of_germ {x : V} {c d : J → ℂ}
    (hc : f =ᶠ[𝓝 x] schmidCartanWallExpansion L c)
    (hd : f =ᶠ[𝓝 x] schmidCartanWallExpansion L d) :
    cartanGroupedCoefficient L c = cartanGroupedCoefficient L d := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hc.symm.trans hd)
  funext ℓ
  by_cases he : ∃ j, L j = ℓ
  · obtain ⟨j, rfl⟩ := he
    exact schmidCartanWallExpansion_fiber_sum_eq_of_eqOn L c d ho ⟨x, hx⟩
      (fun _ hy => hU hy) j
  · push Not at he
    simp [cartanGroupedCoefficient, he]

/-- Germs in a common finite list have constant grouped coefficients on a
preconnected set. The germs are taken in the ambient space, even at the boundary. -/
theorem cartanGroupedCoefficient_eq_of_preconnected {S : Set V} (hS : IsPreconnected S)
    (hloc : ∀ x ∈ S, ∃ c, f =ᶠ[𝓝 x] schmidCartanWallExpansion L c)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) {c d : J → ℂ}
    (hc : f =ᶠ[𝓝 x] schmidCartanWallExpansion L c)
    (hd : f =ᶠ[𝓝 y] schmidCartanWallExpansion L d) :
    cartanGroupedCoefficient L c = cartanGroupedCoefficient L d := by
  let P (a : J → ℂ) := cartanGroupedCoefficient L c = cartanGroupedCoefficient L a
  let U (Q : (J → ℂ) → Prop) := {z | ∃ a, Q a ∧ f =ᶠ[𝓝 z] schmidCartanWallExpansion L a}
  have ho (Q) : IsOpen (U Q) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨a, ha, hz⟩
    filter_upwards [eventually_eventually_nhds.mpr hz] with t ht
    exact ⟨a, ha, ht⟩
  have hdis : Disjoint (U P) (U (fun a => ¬ P a)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
    exact hb (Eq.trans ha (grouped_eq_of_germ L f hza hzb))
  have hsub : S ⊆ U P ∪ U (fun a => ¬ P a) := by
    intro z hz
    obtain ⟨a, hza⟩ := hloc z hz
    by_cases h : P a
    · exact Or.inl ⟨a, h, hza⟩
    · exact Or.inr ⟨a, h, hza⟩
  obtain ⟨a, ha, hya⟩ := hS.subset_left_of_subset_union (ho P) (ho _) hdis hsub
    ⟨x, hx, c, rfl, hc⟩ hy
  exact Eq.trans ha (grouped_eq_of_germ L f hya hd)

theorem schmidCartanWallExpansion_grouped (c : J → ℂ) (x : V) :
    schmidCartanWallExpansion L c x = ∑ ℓ ∈ Finset.univ.image L,
      cartanGroupedCoefficient L c ℓ * Complex.exp (ℓ x) := by
  symm
  unfold schmidCartanWallExpansion cartanGroupedCoefficient
  calc
    _ = ∑ ℓ ∈ Finset.univ.image L, ∑ j ∈ Finset.univ.filter (fun j => L j = ℓ),
        c j * Complex.exp (L j x) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem L hi) _

/-- A compact range of starting points and nonpositive rates on the
outgoing directions give a single bound on the whole preconnected set. -/
theorem exists_bound_of_cartanExponentialGerms [FiniteDimensional ℝ V]
    {S K : Set V} (hS : IsPreconnected S) (hK : IsCompact K)
    (hloc : ∀ x ∈ S, ∃ (c : J → ℂ) (y : V), y ∈ K ∧
      f =ᶠ[𝓝 x] schmidCartanWallExpansion L c ∧
      ∀ j, c j ≠ 0 → (L j x).re ≤ (L j y).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨c, _, _, hc, _⟩ := hloc x₀ hx₀
  let b (y : V) := ∑ ℓ ∈ Finset.univ.image L,
    ‖cartanGroupedCoefficient L c ℓ‖ * Real.exp (ℓ y).re
  have hb : Continuous b := by
    apply continuous_finsetSum
    intro ℓ _
    exact continuous_const.mul (Complex.continuous_re.comp
      ℓ.continuous_of_finiteDimensional).rexp
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨d, y, hy, hd, hle⟩ := hloc x hx
  have he := cartanGroupedCoefficient_eq_of_preconnected L f hS (fun z hz => by
    obtain ⟨a, _, _, ha, _⟩ := hloc z hz
    exact ⟨a, ha⟩) hx₀ hx hc hd
  rw [hd.self_of_nhds, schmidCartanWallExpansion_grouped, ← he]
  refine (norm_sum_le _ _).trans (le_trans (b := b y) ?_
    ((le_abs_self _).trans ((hC y hy).trans (le_max_left _ _))))
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [norm_mul, Complex.norm_exp]
  by_cases hz : cartanGroupedCoefficient L c ℓ = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  by_contra hn
  apply hz
  rw [he]
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hj0
  exact hn ((Finset.mem_filter.mp hj).2 ▸ hle j hj0)

end Langlands.RealReductive
