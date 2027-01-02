import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Group

/-! # Separation of Cartan translates using a dense parabolic cell -/

open Filter Topology
open scoped Pointwise
universe u

namespace Langlands.Aubert.General

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Conditions on a cell `U P` and a family `B` of translations in `P`.
The conjugations by `B` must be equicontinuous at one on `U`. -/
structure CartanCell (U P : Subgroup G) (B : Set G) : Prop where
  dense : Dense ((U : Set G) * (P : Set G))
  slice : ∀ W ∈ 𝓝 (1 : G), ((U : Set G) ∩ W) * (P : Set G) ∈ 𝓝 (1 : G)
  le : B ⊆ P
  equicont : ∀ K : OpenSubgroup G, ∃ W ∈ 𝓝 (1 : G),
    ∀ b ∈ B, ∀ u ∈ U, u ∈ W → b * u * b⁻¹ ∈ K

namespace CartanCell

variable [NonarchimedeanGroup G] {U P : Subgroup G} {B : Set G} (C : CartanCell U P B)

private theorem uniform_conj {X : Set G} (hX : IsCompact X) (K : OpenSubgroup G) :
    ∃ V : OpenSubgroup G, ∀ v ∈ V, ∀ x ∈ X, x * v * x⁻¹ ∈ K := by
  have h : ∀ᶠ v in 𝓝 (1 : G), ∀ x ∈ X, x * v * x⁻¹ ∈ K := by
    apply hX.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : G × G => z.2 * z.1 * z.2⁻¹) :=
      (continuous_snd.mul continuous_fst).mul continuous_snd.inv
    exact (hc.tendsto (1, x)).eventually (K.isOpen.eventually_mem (by simp))
  exact NonarchimedeanGroup.is_nonarchimedean _ h

include C in
private theorem small_move (y : G) (W : Set G) (hW : W ∈ 𝓝 (1 : G)) :
    ∃ v ∈ U, v ∈ W ∧ y * v ∈ (U : Set G) * (P : Set G) := by
  have h : (fun g => y⁻¹ * g) ⁻¹' (((U : Set G) ∩ W) * (P : Set G)) ∈ 𝓝 y := by
    have ht : Tendsto (fun g => y⁻¹ * g) (𝓝 y) (𝓝 (y⁻¹ * y)) :=
      (continuous_const.mul continuous_id).tendsto _
    rw [inv_mul_cancel] at ht
    exact ht (C.slice W hW)
  obtain ⟨g, ⟨u, hu, p, hp, he⟩, v, ⟨hv, hvW⟩, q, hq, he'⟩ := C.dense.inter_nhds_nonempty h
  refine ⟨v, hv, hvW, u, hu, p * q⁻¹, P.mul_mem hp (P.inv_mem hq), ?_⟩
  dsimp only at he he' ⊢
  rw [← mul_assoc, he, ← mul_inv_cancel_left y g, ← he']
  group

variable {l : Filter G} (hB : ∀ᶠ a in l, a ∈ B)
  (hU : ∀ u ∈ U, Tendsto (fun a : G => a * u * a⁻¹) l (𝓝 1))

include C hB hU in
private theorem eventually_move (V K : OpenSubgroup G) {Y : Set G} (hY : IsCompact Y) :
    ∀ᶠ a in l, ∀ y ∈ Y, ∃ v : G, (∀ b ∈ B, b * v * b⁻¹ ∈ V) ∧
      a * (y * v) ∈ (K : Set G) * (P : Set G) := by
  refine hY.induction_on (p := fun T => ∀ᶠ a in l, ∀ y ∈ T, ∃ v : G,
    (∀ b ∈ B, b * v * b⁻¹ ∈ V) ∧ a * (y * v) ∈ (K : Set G) * (P : Set G)) ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ih
    exact ih.mono fun _ h y hy => h y (hst hy)
  · intro s t hs ht
    exact (hs.and ht).mono fun _ h y hy => hy.elim (h.1 y) (h.2 y)
  · intro y _
    obtain ⟨W, hW, hWV⟩ := C.equicont V
    obtain ⟨v, hv, hvW, u, hu, p, hp, he⟩ := C.small_move y W hW
    dsimp only at he
    obtain ⟨Z, hZ, hZK⟩ := C.equicont K
    let T := (fun g => u⁻¹ * (g * v) * p⁻¹) ⁻¹' (((U : Set G) ∩ Z) * (P : Set G))
    have hT : T ∈ 𝓝 y := by
      have hc : Continuous (fun g => u⁻¹ * (g * v) * p⁻¹) :=
        (continuous_const.mul (continuous_id.mul continuous_const)).mul continuous_const
      have ht := hc.tendsto y
      rw [← he, inv_mul_cancel_left, mul_inv_cancel] at ht
      exact ht (C.slice Z hZ)
    refine ⟨T, mem_nhdsWithin_of_mem_nhds hT, ?_⟩
    filter_upwards [hB, (hU u hu) (K.isOpen.mem_nhds K.one_mem)] with a ha hau
    intro g hg
    obtain ⟨w, ⟨hw, hwZ⟩, q, hq, he'⟩ := hg
    dsimp only at he'
    refine ⟨v, fun b hb => hWV b hb v hv hvW, _,
      K.mul_mem hau (hZK a ha w hw hwZ), _, P.mul_mem (C.le ha) (P.mul_mem hq hp), ?_⟩
    have hgw : g * v = u * (w * q) * p := by rw [he']; group
    dsimp only
    rw [hgw]
    group

include C hB hU in
/-- If `a` contracts `U` along a filter and `x b = a y` with bounded `x,y`
and `b ∈ B`, then `x` approaches `P` uniformly. -/
theorem eventually_left_mem (K : OpenSubgroup G) {X Y : Set G} (hX : IsCompact X)
    (hY : IsCompact Y) :
    ∀ᶠ a in l, ∀ b ∈ B, ∀ x ∈ X, ∀ y ∈ Y, x * b = a * y →
      x ∈ (K : Set G) * (P : Set G) := by
  obtain ⟨V, hV⟩ := uniform_conj hX K
  filter_upwards [C.eventually_move hB hU V K hY] with a ha
  intro b hb x hx y hy he
  obtain ⟨v, hv, k, hk, p, hp, h⟩ := ha y hy
  let z := x * (b * v * b⁻¹) * x⁻¹
  have hz : z ∈ K := hV _ (hv b hb) x hx
  refine ⟨z⁻¹ * k, K.mul_mem (K.inv_mem hz) hk, p * b⁻¹, P.mul_mem hp (P.inv_mem (C.le hb)), ?_⟩
  dsimp only at h ⊢
  rw [mul_assoc, ← mul_assoc k, h, ← mul_assoc a, ← he]
  unfold z
  group

private theorem separate {D : Set G} (hD : IsCompact D) (hP : IsClosed (P : Set G))
    (hn : ∀ d ∈ D, d ∉ P) : ∃ K : OpenSubgroup G, ∀ d ∈ D, d ∉ (K : Set G) * (P : Set G) := by
  have h : ∀ᶠ v in 𝓝 (1 : G), ∀ d ∈ D, v⁻¹ * d ∉ P := by
    apply hD.eventually_forall_of_forall_eventually
    intro d hd
    have hc : Continuous (fun z : G × G => z.1⁻¹ * z.2) := continuous_fst.inv.mul continuous_snd
    exact (hc.tendsto (1, d)).eventually (hP.isOpen_compl.eventually_mem (by simpa using hn d hd))
  obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _ h
  refine ⟨K, ?_⟩
  rintro _ hd ⟨v, hv, p, hp, rfl⟩
  exact hK hv _ hd (by simpa using hp)

include C hB hU in
/-- A translate `b` in a compact double translate of a contracting `a`
cannot send a given element into a fixed compact set away from `P` by
conjugation. -/
theorem eventually_avoid (hP : IsClosed (P : Set G)) {D : Set G} (hD : IsCompact D)
    (hn : ∀ d ∈ D, d ∉ P) (u : G) {X Y : Set G} (hX : IsCompact X) (hY : IsCompact Y) :
    ∀ᶠ a in l, ∀ b ∈ B, ∀ x ∈ X, ∀ y ∈ Y, x * b = a * y → b * u * b⁻¹ ∉ D := by
  obtain ⟨K, hK⟩ := separate hD hP hn
  obtain ⟨W, hW⟩ := uniform_conj hX.inv K
  have hyu := hY.image (continuous_id.mul (continuous_const (y := u)))
  filter_upwards [C.eventually_left_mem hB hU W hX hY,
    C.eventually_left_mem hB hU W (hX.mul hD) hyu] with a ha ha'
  intro b hb x hx y hy he hd
  obtain ⟨w, hw, p, hp, h⟩ := ha b hb x hx y hy he
  obtain ⟨w', hw', p', hp', h'⟩ := ha' b hb _ ⟨x, hx, _, hd, rfl⟩ _ ⟨y, hy, rfl⟩ (by
    change x * (b * u * b⁻¹) * b = a * (y * u)
    rw [mul_assoc, inv_mul_cancel_right, ← mul_assoc, he, mul_assoc])
  have hx' : x⁻¹ ∈ X⁻¹ := by simpa using hx
  have hmem := hW (w' * w⁻¹) (W.mul_mem hw' (W.inv_mem hw)) x⁻¹ hx'
  apply hK _ hd
  refine ⟨_, hmem, p⁻¹ * p', P.mul_mem (P.inv_mem hp) hp', ?_⟩
  dsimp only at h h' ⊢
  have heq : x⁻¹ * (w' * w⁻¹) * (x⁻¹)⁻¹ * (p⁻¹ * p') = x⁻¹ * (w' * p') := by
    rw [← h]
    group
  rw [heq, h', inv_mul_cancel_left]

include C hB hU in
/-- To detect a region `S` among the translates, it suffices to find one
conjugation orbit staying in a compact set disjoint from `P` on `B ∖ S`.
Then a contracting family eventually has all boundedly related translates
in `S`. -/
theorem eventually_detect (hP : IsClosed (P : Set G)) (S : Set G)
    (hS : ∃ (u : G) (D : Set G), IsCompact D ∧ (∀ d ∈ D, d ∉ P) ∧
      ∀ b ∈ B, b ∉ S → b * u * b⁻¹ ∈ D) {X Y : Set G} (hX : IsCompact X) (hY : IsCompact Y) :
    ∀ᶠ a in l, ∀ b ∈ B, ∀ x ∈ X, ∀ y ∈ Y, x * b = a * y → b ∈ S := by
  obtain ⟨u, D, hD, hn, h⟩ := hS
  filter_upwards [C.eventually_avoid hB hU hP hD hn u hX hY] with a ha
  exact fun b hb x hx y hy he => by_contra fun h' => ha b hb x hx y hy he (h b hb h')

end CartanCell
end Langlands.Aubert.General
