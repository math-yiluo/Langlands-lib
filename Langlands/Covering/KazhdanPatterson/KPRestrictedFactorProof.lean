import Langlands.Covering.KazhdanPatterson.KPRestrictedFactorStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteFixedSpaceOccurrenceProof
import Langlands.Covering.KazhdanPatterson.KPRestrictedHeckeBoundProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Langlands.Analysis Filter Topology
open scoped InnerProductSpace RestrictedProduct

namespace RestrictedFactor

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

-- The closed convex hull argument of `UnitaryOccurrence.exists_fixedSpace_ne_bot`
-- uses only the displacement bound for the subgroup in question.
private theorem fixed_of_small {Γ : Type} [Group Γ] (π₁ : Γ →* (E →L[ℂ] E))
    (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ) (K : Subgroup Γ) (x : E)
    (hxpos : 0 < ‖x‖) (hKU : ∀ k ∈ K, ‖π₁ k x - x‖ < ‖x‖ / 2) :
    fixedSpace π₁ K ≠ ⊥ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hnorm : ∀ g y, ‖π₁ g y‖ = ‖y‖ := fun g y => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hunit]
  set O : Set E := Set.range fun k : K => π₁ k x with hO
  set C : Set E := closure (convexHull ℝ O) with hC
  have hCconv : Convex ℝ C := (convex_convexHull ℝ O).closure
  have hxO : x ∈ O := ⟨1, by change π₁ 1 x = x; rw [map_one]; rfl⟩
  have hCne : C.Nonempty := ⟨x, subset_closure (subset_convexHull ℝ O hxO)⟩
  have hCinv : ∀ k ∈ K, ∀ y ∈ C, π₁ k y ∈ C := by
    intro k hk y hy
    have himage : (π₁ k) '' convexHull ℝ O ⊆ convexHull ℝ O := by
      have := LinearMap.image_convexHull ((π₁ k).toLinearMap.restrictScalars ℝ) O
      change (π₁ k) '' convexHull ℝ O = convexHull ℝ ((π₁ k) '' O) at this
      rw [this]
      apply convexHull_mono
      rintro _ ⟨_, ⟨k', rfl⟩, rfl⟩
      refine ⟨⟨k * k', K.mul_mem hk k'.2⟩, ?_⟩
      change π₁ (k * k') x = π₁ k (π₁ k' x)
      rw [map_mul]
      rfl
    exact map_mem_closure (π₁ k).continuous hy (fun z hz => himage ⟨z, hz, rfl⟩)
  have hCball : C ⊆ Metric.closedBall x (‖x‖ / 2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall x _)
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hKU k k.2).le
  obtain ⟨v, hvC, hv⟩ :=
    exists_norm_eq_iInf_of_complete_convex hCne isClosed_closure.isComplete hCconv 0
  have hmin : ∀ w ∈ C, ‖v‖ ≤ ‖w‖ := by
    intro w hw
    have h := ciInf_le ⟨0, Set.forall_mem_range.2 fun (w : C) => norm_nonneg (0 - (w : E))⟩ (⟨w, hw⟩ : C)
    rw [← hv] at h
    simpa only [zero_sub, norm_neg] using h
  have hfix : v ∈ fixedSpace π₁ K := by
    rw [mem_fixedSpace]
    intro k hk
    have hw : ‖π₁ k v‖ = ‖v‖ := hnorm k v
    have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • π₁ k v ∈ C :=
      hCconv hvC (hCinv k hk v hvC) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hmin _ hmid
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      at h2
    have hpar := parallelogram_law_with_norm ℂ v (π₁ k v)
    have hsum : 2 * ‖v‖ ≤ ‖v + π₁ k v‖ := by linarith
    have hsq : ‖v - π₁ k v‖ ^ 2 ≤ 0 := by
      nlinarith [mul_le_mul hsum hsum (by positivity) (norm_nonneg _), norm_nonneg v]
    have hz : ‖v - π₁ k v‖ = 0 := by nlinarith [norm_nonneg (v - π₁ k v)]
    rw [norm_eq_zero, sub_eq_zero] at hz
    exact hz.symm
  intro hbot
  have hv0 : v = 0 := by
    have := hfix
    rw [hbot, Submodule.mem_bot] at this
    exact this
  have := hCball hvC
  rw [hv0, Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at this
  linarith

local notation "B" => (Πʳ i, [G i, K i])

private theorem principal_bound [∀ i, TopologicalSpace (G i)] (S : Set ι) (hS : S ∈ cofinite)
    (U : Set B) (hU : U ∈ 𝓝 (1 : B)) :
    ∃ I : Set ι, I.Finite ∧ ∃ t : ∀ i, Set (G i), (∀ i, t i ∈ 𝓝 1) ∧
      ∀ b : B, (∀ i ∈ S, b i ∈ K i) → (∀ i ∈ I, b i ∈ t i) → b ∈ U := by
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr hS
  let f := RestrictedProduct.inclusion G (fun i => (K i : Set (G i))) h
  have hf : Continuous f := RestrictedProduct.continuous_inclusion h
  have hV : f ⁻¹' U ∈ 𝓝 (1 : Πʳ i, [G i, K i]_[𝓟 S]) := hf.continuousAt.preimage_mem_nhds hU
  rw [RestrictedProduct.isEmbedding_coe_of_principal.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨V, hV, hVU⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hIV⟩ := hV
  refine ⟨I, hI, t, ht, fun b hb ht' => ?_⟩
  let b' : Πʳ i, [G i, K i]_[𝓟 S] := ⟨b, eventually_principal.mpr hb⟩
  exact hVU (a := b') (hIV ht')

private theorem small_level [∀ i, TopologicalSpace (G i)]
    (P : ∀ i, Subgroup (G i) → Prop)
    (hs : ∀ i, ∀ U ∈ 𝓝 (1 : G i), ∃ L : Subgroup (G i), (L : Set (G i)) ⊆ U ∧ P i L)
    (ha : ∀ᶠ i in cofinite, P i (K i)) (U : Set B) (hU : U ∈ 𝓝 (1 : B)) :
    ∃ L : ∀ i, Subgroup (G i), (∀ᶠ i in cofinite, L i = K i) ∧ (∀ i, P i (L i)) ∧
      ∀ b : B, (∀ i, b i ∈ L i) → ∃ c ∈ U, ∃ d ∈ U, b = c * d := by
  classical
  obtain ⟨I, hI, t, ht, hIU⟩ := principal_bound K Set.univ univ_mem U hU
  let S := {i | P i (K i)} ∩ Iᶜ
  have hS : S ∈ cofinite := inter_mem ha hI.compl_mem_cofinite
  obtain ⟨J, _, u, hu, hJU⟩ := principal_bound K S hS U hU
  choose M hM hP using fun i => hs i (u i) (hu i)
  let L : ∀ i, Subgroup (G i) := fun i => if i ∈ S then K i else M i
  refine ⟨L, Filter.mem_of_superset hS ?_, ?_, ?_⟩
  · intro i hi; exact ite_eq_left hi
  · intro i
    dsimp only [L]
    split
    · rename_i h; exact h.1
    · exact hP i
  · intro b hb
    let c : B := ⟨fun i => if i ∈ S then b i else 1, b.eventually.mono fun i h => by
      dsimp only; split <;> first | exact h | exact (K i).one_mem⟩
    let d : B := ⟨fun i => if i ∈ S then 1 else b i, b.eventually.mono fun i h => by
      dsimp only; split <;> first | exact h | exact (K i).one_mem⟩
    refine ⟨c, hIU c ?_ ?_, d, hJU d ?_ ?_, ?_⟩
    · intro i _
      change (if i ∈ S then b i else 1) ∈ K i
      split
      · rename_i hi; simpa only [L, ite_eq_left hi] using hb i
      · exact (K i).one_mem
    · intro i hi
      have hn : i ∉ S := fun h => h.2 hi
      change (if i ∈ S then b i else 1) ∈ t i
      rw [ite_eq_right hn]; exact mem_of_mem_nhds (ht i)
    · intro i hi
      change (if i ∈ S then 1 else b i) ∈ K i
      rw [ite_eq_left hi]; exact (K i).one_mem
    · intro i _
      change (if i ∈ S then 1 else b i) ∈ u i
      split
      · exact mem_of_mem_nhds (hu i)
      · rename_i hi; exact hM i (by change b i ∈ M i; simpa only [L, ite_eq_right hi] using hb i)
    · apply RestrictedProduct.ext
      intro i
      change b i = (if i ∈ S then b i else 1) * (if i ∈ S then 1 else b i)
      split <;> simp

private def changeLevel {L : ∀ i, Subgroup (G i)} (h : ∀ᶠ i in cofinite, L i = K i) :
    (Πʳ i, [G i, L i]) ≃* B where
  toFun b := ⟨b, by filter_upwards [b.eventually, h] with i hi he using he ▸ hi⟩
  invFun b := ⟨b, by filter_upwards [b.eventually, h] with i hi he using he.symm ▸ hi⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end RestrictedFactor

open RestrictedFactor

/-- Isolate an irreducible factor of a commuting group by choosing a level
with nonzero fixed space and finite-dimensional compressed algebra. -/
theorem kpRestrictedFactor : KPRestrictedFactorStatement := by
  intro ι _ G _ _ K H _ E _ _ _ _ π σ hπ hc hσ hcomm hi A hs ha
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let U := {g | ‖π g x - x‖ < ‖x‖ / 4}
  have hU : U ∈ 𝓝 1 := by
    refine IsOpen.mem_nhds (isOpen_lt ((hc x).sub continuous_const).norm continuous_const) ?_
    change ‖π 1 x - x‖ < ‖x‖ / 4
    rw [map_one]; change ‖x - x‖ < ‖x‖ / 4
    rw [sub_self, norm_zero]; positivity
  obtain ⟨L, hL, hfd, hsmall⟩ := small_level K (fun i J => FiniteDimensional ℂ (A i J)) hs
    (ha.mono fun _ h => h.1) U hU
  let e := changeLevel K hL
  let τ := π.comp e.toMonoidHom
  have ht : ∀ b y z, ⟪τ b y, τ b z⟫_ℂ = ⟪y, z⟫_ℂ := fun b => hπ (e b)
  have hne : fixedSpace τ (kpProductLevel L) ≠ ⊥ := by
    apply fixed_of_small τ ht _ x hxpos
    intro b hb
    obtain ⟨c, hc', d, hd', hcd⟩ := hsmall (e b) hb
    change ‖π (e b) x - x‖ < _
    rw [hcd, map_mul]
    change ‖π c (π d x) - x‖ < _
    have he : ‖π c (π d x) - π c x‖ = ‖π d x - x‖ := by
      rw [← map_sub, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hπ]
    change ‖π c x - x‖ < ‖x‖ / 4 at hc'
    change ‖π d x - x‖ < ‖x‖ / 4 at hd'
    linarith [norm_sub_le_norm_sub_add_norm_sub (π c (π d x)) (π c x) x]
  have hfin : FiniteDimensional ℂ (heckeAlgebra τ (kpProductLevel L)) := by
    apply kpRestrictedHeckeBound ι G L E τ ht
    · intro i; exact hfd i
    · filter_upwards [hL, ha] with i he ha'
      let p := fun J : Subgroup (G i) => ∀ a ∈ A i J, ∃ c : ℂ, a = c • 1
      exact (congrArg p he).mpr ha'.2
  have hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) → (∀ b, ∀ y ∈ Q, τ b y ∈ Q) →
      (∀ h, ∀ y ∈ Q, σ h y ∈ Q) → Q = ⊥ ∨ Q = ⊤ := by
    intro Q hQ hb
    apply hi Q hQ
    intro b
    obtain ⟨b, rfl⟩ := e.surjective b
    exact hb b
  obtain ⟨W, hW, hir, hsc⟩ := kpDiscreteFixedSpaceOccurrence _ H E τ σ hσ
    (fun h b => hcomm h (e b)) hirr (kpProductLevel L) hne hfin
  refine ⟨W, hir, ?_, ?_⟩
  · intro b; obtain ⟨b, rfl⟩ := e.surjective b; exact hsc b
  · have hS : {i | L i ≠ K i}.Finite := hL
    refine ⟨hS.toFinset, fun b hb hbS y hy => ?_⟩
    have hmem : e.symm b ∈ kpProductLevel L := by
      intro i
      change b i ∈ L i
      by_cases he : L i = K i
      · rw [he]; exact hb i
      · rw [hbS i (hS.mem_toFinset.mpr he)]; exact (L i).one_mem
    have := (mem_fixedSpace.mp (hW hy)) (e.symm b) hmem
    change π (e (e.symm b)) y = y at this
    rwa [e.apply_symm_apply] at this

end Langlands.KazhdanPatterson
