import Langlands.Stabilization.Geometric.LocalHeightSlice
import Langlands.Stabilization.Local.AlmostCompactProof

/-! # Compact extension from one height per central orbit -/

noncomputable section
open Set Topology
open scoped Classical Pointwise

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric
open Local HarishChandraSchwartz TraceFormula.Ordinary

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]
  (D : HeightChart M B) (Z : Subgroup M)

/-- One height in each orbit of the central height translations. -/
structure HeightSection (T : Set B) : Prop where
  covers : ∀ x, ∃ z : Z, D.height (z.val * x) ∈ T
  unique : ∀ x, D.height x ∈ T → ∀ z : Z, D.height (z.val * x) ∈ T →
    D.height (z.val * x) = D.height x

theorem selectedHeight_section : HeightSection D Z (range (selectedHeight D Z)) := by
  have he (x : M) (hx : D.height x ∈ range (selectedHeight D Z)) :
      D.height x = selectedHeight D Z x := by
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz⟩ := exists_translate_selectedHeight D Z y
    have eq := centralHeightOrbit_eq D Z z (hz.trans hy)
    rw [← hy]
    simp only [selectedHeight, LocallyConstant.coe_mk, eq]
  constructor
  · intro x
    obtain ⟨z, hz⟩ := exists_translate_selectedHeight D Z x
    exact ⟨z, x, hz.symm⟩
  · intro x hx z hz
    rw [he _ hz, he _ hx]
    have eq := centralHeightOrbit_eq D Z (x := x) (x' := z.val * x) z rfl
    simp only [selectedHeight, LocallyConstant.coe_mk, eq]

namespace HeightSection

variable {D Z} {T : Set B} (t : HeightSection D Z T) (ζ : Z →* Circle)

include t in
/-- A character law for the subgroup of height zero suffices to extend
values on the chosen heights to a function with the full character. -/
theorem extend {f : M → ℂ}
    (fix : ∀ z : Z, D.linear (Additive.ofMul z.val) = 0 →
      ∀ x, (ζ z : ℂ) * f (z.val * x) = f x) :
    ∃ g : M → ℂ, ∀ x, ∀ z : Z, D.height (z.val * x) ∈ T →
      g x = (ζ z : ℂ) * f (z.val * x) := by
  choose w hw using t.covers
  refine ⟨fun x => (ζ (w x) : ℂ) * f ((w x).val * x), fun x z hz => ?_⟩
  have he := t.unique (z.val * x) hz (w x * z⁻¹) (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    exact hw x)
  rw [height_mul_left] at he
  have h := fix _ (add_left_cancel (he.trans (add_zero _).symm)) (z.val * x)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at h
  dsimp only
  rw [← h, ← mul_assoc, mul_comm (ζ z : ℂ), ← Circle.coe_mul, ← map_mul, inv_mul_cancel_right]

include t in
theorem compact_extension [IsTopologicalGroup M] (hc : Z ≤ Subgroup.center M)
    {f : M → ℂ} {K : CompactOpenSubgroup M} (hf : IsBiInvariant K.toSubgroup f)
    (hs : HasCompactSupportModulo Z f)
    (fix : ∀ z : Z, D.linear (Additive.ofMul z.val) = 0 →
      ∀ x, (ζ z : ℂ) * f (z.val * x) = f x) :
    ∃ g : M → ℂ, IsEquivariant Z ζ g ∧ HasCompactSupportModulo Z g ∧
      (∃ L : CompactOpenSubgroup M, IsBiInvariant L.toSubgroup g) ∧
      ∀ x, D.height x ∈ T → g x = f x := by
  obtain ⟨g, hg⟩ := t.extend ζ fix
  let L : CompactOpenSubgroup M := ⟨K.1 ⊓ D.kernel, K.2.inter_right D.kernel.isClosed⟩
  have bi : IsBiInvariant L.toSubgroup g := by
    intro k hk l hl x
    obtain ⟨z, hz⟩ := t.covers x
    have eq : z.val * (k * x * l) = k * (z.val * x) * l := by
      rw [← mul_assoc, ← mul_assoc, ← Subgroup.mem_center_iff.mp (hc z.property) k, mul_assoc k]
    rw [hg x z hz, hg _ z (by rwa [eq, D.height_bi hk.2 hl.2]), eq, hf k hk.1 l hl.1]
  refine ⟨g, ?_, ?_, ⟨L, bi⟩, ?_⟩
  · intro z x
    obtain ⟨w, hw⟩ := t.covers (z.val * x)
    rw [hg _ w hw, hg x (w * z) (by rwa [Subgroup.coe_mul, mul_assoc]),
      Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul,
      mul_comm (ζ w : ℂ) (ζ z : ℂ), mul_assoc (ζ z : ℂ),
      inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  · obtain ⟨C, hC, hs⟩ := hs
    refine ⟨C, hC, ?_⟩
    rw [tsupport, (show IsClosed (Function.support g) from
      (bi.isLocallyConstant.isClopen_fiber 0).compl.isClosed).closure_eq]
    intro x hx
    obtain ⟨z, hz⟩ := t.covers x
    have hn : f (z.val * x) ≠ 0 := fun he => hx (by rw [hg x z hz, he, mul_zero])
    obtain ⟨a, ha, b, hb, he⟩ := hs (subset_tsupport f hn)
    exact ⟨z.val⁻¹ * a, Z.mul_mem (Z.inv_mem z.property) ha, b, hb,
      by dsimp only at he ⊢; rw [mul_assoc, he, inv_mul_cancel_left]⟩
  · intro x hx
    simpa using hg x 1 (by simpa using hx)

/-- The section can be taken in a projected height even when the full
height used for compactness of the fibres is different. -/
theorem centralCompact_extension [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M] {A : Type w} [AddCommGroup A] (D' : HeightChart M A)
    (hZ : ∀ a : A, IsCompact ((Z : Set M) ∩ (fun x => D'.linear (Additive.ofMul x)) ⁻¹' {a}))
    (hc : Z ≤ Subgroup.center M) {f : M → ℂ} {K : CompactOpenSubgroup M}
    (hf : IsBiInvariant K.toSubgroup f) (hs : HasCompactSupportModulo Z f)
    (fix : ∀ z : Z, D.linear (Additive.ofMul z.val) = 0 →
      ∀ x, (ζ z : ℂ) * f (z.val * x) = f x) (t : HeightSection D Z T) :
    ∃ g : centralCompact D' Z ζ, ∀ x, D.height x ∈ T → g.val.val x = f x := by
  obtain ⟨g, he, hg, hl, hv⟩ := t.compact_extension ζ hc hf hs fix
  obtain ⟨v, hm, rfl⟩ := exists_mem_centralCompact D' ζ hZ hl he hg
  exact ⟨⟨v, hm⟩, hv⟩

end HeightSection
end Langlands.Stabilization.Geometric
