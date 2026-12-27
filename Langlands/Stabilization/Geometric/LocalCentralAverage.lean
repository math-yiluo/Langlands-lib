import Langlands.Stabilization.Geometric.LocalHeightSlice
import Langlands.Stabilization.Local.AlmostCompactProof

/-! # Recovering equivariance by finite averaging and translation in height -/

noncomputable section
open Set Topology Filter
open scoped Classical

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Geometric
open Local HarishChandraSchwartz TraceFormula.Ordinary

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]
  (D : HeightChart M B) {Z : Subgroup M} (ζ : Z →* Circle)

/-- Translation normalized to fix tests with inverse central character. -/
def centralTwist (z : Z) : Module.End ℂ (M → ℂ) where
  toFun f x := (ζ z : ℂ) * f (z.val * x)
  map_add' f g := by ext; exact mul_add _ _ _
  map_smul' c f := by ext; exact mul_left_comm _ _ _

namespace centralTwist

omit [TopologicalSpace M] in
theorem mul (z w : Z) (f : M → ℂ) :
    centralTwist ζ z (centralTwist ζ w f) = centralTwist ζ (w * z) f := by
  ext x
  change (ζ z : ℂ) * ((ζ w : ℂ) * f (w.val * (z.val * x))) =
    (ζ (w * z) : ℂ) * f ((w * z).val * x)
  rw [map_mul, Circle.coe_mul, Subgroup.coe_mul, mul_assoc w.val]
  ring

omit [TopologicalSpace M] in
theorem one (f : M → ℂ) : centralTwist ζ 1 f = f := by
  ext x
  simp [centralTwist]

/-- Only the distinct translates by elements of zero height enter the average. -/
def orbit (f : M → ℂ) : Set (M → ℂ) :=
  (fun z : Z => centralTwist ζ z f) '' {z : Z | D.linear (Additive.ofMul z.val) = 0}

theorem finite_orbit [IsTopologicalGroup M] (hζ : IsLocallyConstant ζ)
    {f : M → ℂ} {K : CompactOpenSubgroup M} (hf : IsBiInvariant K.toSubgroup f)
    {L : Set Z} (hL : IsCompact L)
    (cover : ∀ z : Z, D.linear (Additive.ofMul z.val) = 0 →
      ∃ w ∈ L, centralTwist ζ z f = centralTwist ζ w f) :
    (orbit D ζ f).Finite := by
  have hl : IsLocallyConstant (fun z : Z => centralTwist ζ z f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have ht : Tendsto (fun w : Z => w.val / z.val) (𝓝 z) (𝓝 1) := by
      simpa only [div_self'] using
        (continuous_subtype_val.div_const z.val).tendsto z
    have hm := ht (K.1.isOpen.mem_nhds K.toSubgroup.one_mem)
    filter_upwards [hm, (IsLocallyConstant.iff_eventually_eq _).mp hζ z] with w hw he
    ext x
    change (ζ w : ℂ) * f (w.val * x) = (ζ z : ℂ) * f (z.val * x)
    rw [he]
    congr 1
    simpa only [mul_one, ← mul_assoc, div_mul_cancel] using
      hf (w.val / z.val) hw 1 K.toSubgroup.one_mem (z.val * x)
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  apply ((hl.comp_continuous (continuous_subtype_val (p := (· ∈ L)))).range_finite).subset
  rintro g ⟨z, hz, rfl⟩
  obtain ⟨w, hw, e⟩ := cover z hz
  exact ⟨⟨w, hw⟩, e.symm⟩

theorem average_fixed {f : M → ℂ} {s : Finset (M → ℂ)}
    (hs : ∀ g, g ∈ s ↔ g ∈ orbit D ζ f) (z : Z) (hz : D.linear (Additive.ofMul z.val) = 0) :
    centralTwist ζ z ((s.card : ℂ)⁻¹ • ∑ g ∈ s, g) = (s.card : ℂ)⁻¹ • ∑ g ∈ s, g := by
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun g _ => centralTwist ζ z g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g hg
    obtain ⟨w, hw, rfl⟩ := (hs g).mp hg
    refine (hs _).mpr ⟨w * z, ?_, (mul ζ z w f).symm⟩
    change D.linear (Additive.ofMul w.val) = 0 at hw
    change D.linear (Additive.ofMul (w * z).val) = 0
    rw [Subgroup.coe_mul, ofMul_mul, map_add, hw, hz, add_zero]
  · intro g _ k _ he
    have e := congrArg (centralTwist ζ z⁻¹) he
    rwa [mul, mul, mul_inv_cancel, one, one] at e
  · intro g hg
    obtain ⟨w, hw, rfl⟩ := (hs g).mp hg
    refine ⟨centralTwist ζ (w * z⁻¹) f, (hs _).mpr ⟨_, ?_, rfl⟩, ?_⟩
    · change D.linear (Additive.ofMul w.val) = 0 at hw
      change D.linear (Additive.ofMul (w * z⁻¹).val) = 0
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ofMul_mul, ofMul_inv, map_add, map_neg, hw, hz]
      simp
    · rw [mul, inv_mul_cancel_right]

/-- A test fixed by all twists of height zero can be made equivariant by
choosing one height in each orbit. Each resulting slice uses just one twist. -/
theorem extend {g : M → ℂ}
    (fix : ∀ z : Z, D.linear (Additive.ofMul z.val) = 0 → centralTwist ζ z g = g) :
    ∃ f : M → ℂ, IsEquivariant Z ζ f ∧
      ∀ b, ∃ z : Z, ∀ x, D.height x = b → f x = centralTwist ζ z g x := by
  choose w hw using exists_translate_selectedHeight D Z
  have eq (x y : M) (a b : Z) (e : D.height x = D.height y)
      (he : D.height (a.val * x) = D.height (b.val * y)) :
      centralTwist ζ a g = centralTwist ζ b g := by
    rw [height_mul_left, height_mul_left, e] at he
    have h : D.linear (Additive.ofMul (a * b⁻¹).val) = 0 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ofMul_mul, ofMul_inv, map_add, map_neg,
        add_left_cancel he, add_neg_cancel]
    simpa only [mul, inv_mul_cancel_right] using congrArg (centralTwist ζ b) (fix _ h)
  refine ⟨fun x => centralTwist ζ (w x) g x, ?_, ?_⟩
  · intro z x
    have e := centralHeightOrbit_eq D Z (x := x) (x' := z.val * x) z rfl
    have eh : selectedHeight D Z x = selectedHeight D Z (z.val * x) := by
      simp only [selectedHeight, LocallyConstant.coe_mk, e]
    have h := eq x x (w (z.val * x) * z) (w x) rfl (by
      rw [Subgroup.coe_mul, mul_assoc, hw, hw, eh])
    rw [← mul ζ z] at h
    dsimp only
    rw [← congrFun h x]
    exact (inv_mul_cancel_left₀ (Circle.coe_ne_zero (ζ z)) _).symm
  · intro b
    by_cases hb : ∃ x, D.height x = b
    · obtain ⟨x, rfl⟩ := hb
      refine ⟨w x, fun y hy => congrFun (eq y x (w y) (w x) hy ?_) y⟩
      have e := centralHeightOrbit_eq D Z (x := y) (x' := x) 1 (by simpa using hy)
      rw [hw, hw]
      simp only [selectedHeight, LocallyConstant.coe_mk, e]
    · exact ⟨1, fun x hx => (hb ⟨x, hx⟩).elim⟩

/-- Given a property closed under finite averages and true of every twist,
choose an equivariant test which agrees on each height fibre with a test
having this property. The level can be taken independent of the fibre. -/
theorem exists_equivariant [IsTopologicalGroup M] (hc : Z ≤ Subgroup.center M)
    {f : M → ℂ} {K : CompactOpenSubgroup M} (hf : IsBiInvariant K.toSubgroup f)
    (hfin : (orbit D ζ f).Finite) (P : (M → ℂ) → Prop)
    (av : ∀ (s : Finset (M → ℂ)) (g : (M → ℂ) → M → ℂ), s.Nonempty →
      (∀ i ∈ s, P (g i)) → P ((s.card : ℂ)⁻¹ • ∑ i ∈ s, g i))
    (good : ∀ z : Z, P (centralTwist ζ z f)) :
    ∃ F : M → ℂ, IsEquivariant Z ζ F ∧
      (∃ L : CompactOpenSubgroup M, IsBiInvariant L.toSubgroup F) ∧
      ∀ b, ∃ g, P g ∧ ∀ x, D.height x = b → F x = g x := by
  let s := hfin.toFinset
  have hs : ∀ i, i ∈ s ↔ i ∈ orbit D ζ f := fun i => hfin.mem_toFinset
  have hn : s.Nonempty := ⟨_, (hs _).mpr ⟨1, by simp, rfl⟩⟩
  let a := (s.card : ℂ)⁻¹ • ∑ i ∈ s, i
  obtain ⟨F, he, ht⟩ := extend D ζ (g := a) (average_fixed D ζ hs)
  have ht' (z : Z) (i : M → ℂ) (hi : i ∈ s) :
      ∃ w : Z, centralTwist ζ z i = centralTwist ζ w f := by
    obtain ⟨u, _, rfl⟩ := (hs i).mp hi
    exact ⟨u * z, mul ζ z u f⟩
  have hb (z : Z) : IsBiInvariant K.toSubgroup (centralTwist ζ z a) := by
    unfold a
    rw [map_smul, map_sum]
    apply IsBiInvariant.smul
    intro k hk l hl x
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨w, e⟩ := ht' z i hi
    rw [e]
    change (ζ w : ℂ) * f (w.val * (k * x * l)) = (ζ w : ℂ) * f (w.val * x)
    have comm : k * w.val = w.val * k := Subgroup.mem_center_iff.mp (hc w.property) k
    rw [← mul_assoc, ← mul_assoc, ← comm, mul_assoc k, hf k hk l hl]
  refine ⟨F, he, ?_, ?_⟩
  · let L : CompactOpenSubgroup M := ⟨K.1 ⊓ D.kernel, K.2.inter_right D.kernel.isClosed⟩
    refine ⟨L, fun k hk l hl x => ?_⟩
    obtain ⟨z, h⟩ := ht (D.height x)
    rw [h _ (D.height_bi hk.2 hl.2 x), h x rfl, hb z k hk.1 l hl.1]
  · intro b
    obtain ⟨z, h⟩ := ht b
    refine ⟨_, ?_, h⟩
    unfold a
    rw [map_smul, map_sum]
    apply av s _ hn
    intro i hi
    obtain ⟨w, e⟩ := ht' z i hi
    rw [e]
    exact good w

end centralTwist
end Langlands.Stabilization.Geometric
