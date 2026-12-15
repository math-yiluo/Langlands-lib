import Langlands.Shimura.PEL.HarrisKottwitzTripleOrbitCount

/-! # Representatives at the source of a Hecke correspondence -/

noncomputable section
open Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzLocal
open Langlands.TraceFormula Langlands.QuotientIntegration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : CompactOpenLevel G) (a γ : G)

theorem orbitLevelTest_ne_zero_iff (x : G) : orbitLevelTest U a x ≠ 0 ↔
    ∃ k l : U.subgroup, x = k.val * a * l.val := by
  classical
  unfold orbitLevelTest complexHeckeFunction LevelHecke.doubleCoset
  rw [heckeElement_apply]
  constructor
  · intro h
    split at h
    next hx =>
      obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hx
      refine ⟨k, ⟨(k.val * a)⁻¹ * x, QuotientGroup.eq.mp hk⟩, ?_⟩
      exact (mul_inv_cancel_left _ _).symm
    next => simp at h
  · rintro ⟨k, l, rfl⟩
    have hm : (↑(k.val * a * l.val) : G ⧸ U.subgroup) ∈
        MulAction.orbit U.subgroup (↑a : G ⧸ U.subgroup) := by
      refine ⟨k, QuotientGroup.eq.mpr ?_⟩
      change (k.val * a)⁻¹ * (k.val * a * l.val) ∈ U.subgroup
      rw [inv_mul_cancel_left]
      exact l.property
    rw [ite_eq_left hm]
    simp

/-- Equality of the two images at level `U` in ordinary group coordinates. -/
def HeckeFixedAt (x : G) : Prop := a⁻¹ * (x⁻¹ * γ * x) ∈ U.subgroup

omit [IsTopologicalGroup G] in
theorem heckeFixedAt_iff (x : G) : HeckeFixedAt U a γ x ↔
    (↑(x * a) : G ⧸ U.subgroup) = ↑(γ * x) := by
  rw [QuotientGroup.eq, mul_inv_rev]
  simp only [HeckeFixedAt, mul_assoc]

theorem HeckeFixedAt.support {x : G} (hx : HeckeFixedAt U a γ x) :
    orbitLevelTest U a (x⁻¹ * γ * x) ≠ 0 := by
  exact (orbitLevelTest_ne_zero_iff U a _).mpr ⟨1, ⟨_, hx⟩, by
    change _ = 1 * a * (a⁻¹ * _)
    rw [one_mul, mul_inv_cancel_left]⟩

theorem exists_heckeFixedAt {x : G} (hx : orbitLevelTest U a (x⁻¹ * γ * x) ≠ 0) :
    ∃ k : U.subgroup, HeckeFixedAt U a γ (x * k.val) := by
  obtain ⟨k, l, he⟩ := (orbitLevelTest_ne_zero_iff U a _).mp hx
  refine ⟨k, ?_⟩
  have h : (x * k.val)⁻¹ * γ * (x * k.val) = k.val⁻¹ * (x⁻¹ * γ * x) * k.val := by group
  rw [HeckeFixedAt, h, he, mul_assoc k.val, inv_mul_cancel_left, mul_assoc, inv_mul_cancel_left]
  exact U.subgroup.mul_mem l.property k.property

theorem heckeFixedAt_unique {x k : G} (hx : HeckeFixedAt U a γ x)
    (hk : k ∈ U.subgroup) (hy : HeckeFixedAt U a γ (x * k)) :
    k ∈ (U.heckeLevel U a).subgroup := by
  refine mem_heckeLevel.mpr ⟨hk, ?_⟩
  have h : a⁻¹ * k * a = (a⁻¹ * (x⁻¹ * γ * x)) * k *
      (a⁻¹ * ((x * k)⁻¹ * γ * (x * k)))⁻¹ := by group
  rw [h]
  exact U.subgroup.mul_mem (U.subgroup.mul_mem hx hk) (U.subgroup.inv_mem hy)

theorem mem_inverseOpposite_heckeLevel (V : CompactOpenLevel Gᵐᵒᵖ) (g : Gᵐᵒᵖ) (x : G) :
    x ∈ (V.heckeLevel V g).inverseOpposite.subgroup ↔
      x ∈ (V.inverseOpposite.heckeLevel V.inverseOpposite g.unop⁻¹).subgroup := by
  rw [CompactOpenLevel.mem_inverseOpposite, mem_heckeLevel, mem_heckeLevel,
    CompactOpenLevel.mem_inverseOpposite, CompactOpenLevel.mem_inverseOpposite]
  simp [mul_assoc]

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (V : CompactOpenLevel P) (b δ : P) (θ : P →* P)

/-- A pair of ordinary and crystalline conjugators satisfying the fixed
condition and the prescribed relative position. -/
structure HeckeOrbitRepresentative where
  pair : G × P
  fixed : HeckeFixedAt U a γ pair.1
  position : ∃ k l : V.subgroup, pair.2⁻¹ * δ * θ pair.2 = k.val * b * l.val

namespace HeckeOrbitRepresentative

variable {U a γ V b δ θ}
  {Λ : Subgroup (G × P)}
  (hΛ : Λ ≤ (twistedCentralizer (MonoidHom.id G) γ).prod (twistedCentralizer θ δ))
  (hθ : ∀ x ∈ V.subgroup, θ x ∈ V.subgroup)

local notation "F" => ordinaryTwistedTest θ γ δ (orbitLevelTest U a) (orbitLevelTest V b)
local notation "K" => U.openSubgroup.prod V.openSubgroup
local notation "Rep" => HeckeOrbitRepresentative U a γ V b δ θ

include hΛ hθ in
private theorem test_out (x : G × P) :
    F (DoubleCoset.mk Λ (K).toSubgroup x).out = F x := by
  obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.mk_out_eq_mul Λ (K).toSubgroup x
  rw [e, mul_assoc, ordinaryTwistedTest_left θ γ δ _ _ ⟨h, hΛ hh⟩]
  simp only [ordinaryTwistedTest, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, map_mul]
  simpa only [mul_assoc] using congrArg₂ (· * ·)
    (orbitLevelTest_invariant U a _ (U.subgroup.inv_mem hk.1) _ hk.1 (x.1⁻¹ * γ * x.1))
    (orbitLevelTest_invariant V b _ (V.subgroup.inv_mem hk.2) _ (hθ _ hk.2) (x.2⁻¹ * δ * θ x.2))

/-- Forget the extra away level and take the orbit of the pair. -/
def toLevelOrbits (z : Rep) : SupportedLevelOrbits Λ K F :=
  ⟨DoubleCoset.mk Λ (K).toSubgroup z.pair, by
    rw [test_out hΛ hθ]
    exact mul_ne_zero (HeckeFixedAt.support U a γ z.fixed)
      ((orbitLevelTest_ne_zero_iff V b _).mpr z.position)⟩

theorem surjective_toLevelOrbits : Function.Surjective
    (toLevelOrbits (U := U) (a := a) (b := b) hΛ hθ) := by
  rintro ⟨q, hq⟩
  change F q.out ≠ 0 at hq
  unfold ordinaryTwistedTest at hq
  obtain ⟨k, hk⟩ := exists_heckeFixedAt U a γ (left_ne_zero_of_mul hq)
  let z : Rep := ⟨q.out * (k.val, 1), hk, by
    simp only [Prod.snd_mul, mul_one]
    exact (orbitLevelTest_ne_zero_iff V b _).mp (right_ne_zero_of_mul hq)⟩
  refine ⟨z, Subtype.ext ?_⟩
  let l : (K).toSubgroup := ⟨(k.val, 1), k.property, V.subgroup.one_mem⟩
  exact (DoubleCoset.mk_mul_mem l q.out).trans (DoubleCoset.out_eq' q)

/-- Two representatives describe the same orbit exactly when the diagonal
identifies them at the source level of the correspondence. -/
theorem toLevelOrbits_eq_iff (x y : Rep) : toLevelOrbits hΛ hθ x = toLevelOrbits hΛ hθ y ↔
    ∃ h : Λ, (h.val * x.pair)⁻¹ * y.pair ∈ (U.heckeLevel U a).subgroup.prod V.subgroup := by
  unfold SupportedLevelOrbits
  rw [Subtype.ext_iff]
  change DoubleCoset.mk Λ (K).toSubgroup x.pair = DoubleCoset.mk Λ (K).toSubgroup y.pair ↔ _
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k, hk, he⟩
    refine ⟨⟨h, hh⟩, ?_⟩
    rw [he, inv_mul_cancel_left]
    refine ⟨heckeFixedAt_unique U a γ (x := h.1 * x.pair.1) ?_ hk.1 ?_, hk.2⟩
    · have hc := twistedConj_left_mul (MonoidHom.id G) γ ⟨h.1, (hΛ hh).1⟩ x.pair.1
      change (h.1 * x.pair.1)⁻¹ * γ * (h.1 * x.pair.1) = x.pair.1⁻¹ * γ * x.pair.1 at hc
      rw [HeckeFixedAt, hc]
      exact x.fixed
    · have hy := y.fixed
      rw [he] at hy
      exact hy
  · rintro ⟨h, hk⟩
    exact ⟨h.val, h.property, _, ⟨(mem_heckeLevel.mp hk.1).1, hk.2⟩, (mul_inv_cancel_left _ _).symm⟩

end HeckeOrbitRepresentative
end Langlands.Shimura.PEL.KottwitzPointCount
