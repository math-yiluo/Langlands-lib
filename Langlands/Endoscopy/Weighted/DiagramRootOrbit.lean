import Langlands.Endoscopy.Weighted.DiagramAmbientRegular
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.RootFactorVariation
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Indivisible restricted roots in a diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramCentersProof

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- The restriction of an ambient root to the fixed lattice. -/
def diagramRestriction (α : D.I) : Module.Dual ℤ G.Y := (D.datum.root' α).comp C.g

/-- The fixed-to-quotient map has image containing `T.n` times the target. -/
theorem DiagramAmbient.mul_mem_image (y : D'.Y) : ∃ z, T.π (C.g z) = T.n • y := by
  obtain ⟨x, rfl⟩ := T.quotient.onto y
  obtain ⟨z, hz⟩ := (C.fixed _).mpr (twist_diagramNorm T.quotient x)
  exact ⟨z, by rw [hz, pi_diagramNorm T.quotient]⟩

theorem DiagramAmbient.character_ext {χ ψ : D'.X}
    (h : ∀ y, D'.datum.toLinearMap χ (T.π (C.g y)) = D'.datum.toLinearMap ψ (T.π (C.g y))) :
    χ = ψ := by
  apply (LinearMap.IsPerfPair.bijective_left D'.datum.toLinearMap).injective
  ext y
  obtain ⟨z, hz⟩ := C.mul_mem_image y
  have he := h z
  rw [hz, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr T.quotient.positive.ne') he

theorem IsDiagramNorm.on_fixed {α : D.I} {χ : D'.X} (h : IsDiagramNorm T α χ) (y : G.Y) :
    D'.datum.toLinearMap χ (T.π (C.g y)) =
      (Function.minimalPeriod T.θ.indexEquiv α : ℤ) * diagramRestriction C α y := by
  have hf := (C.fixed _).mp (show C.g y ∈ LinearMap.range C.g from ⟨y, rfl⟩)
  rw [h, diagramRootSum]
  simp only [twist_pow_fixed hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

theorem IsDiagramNorm.eq_iff {α β : D.I} {χ ψ : D'.X}
    (ha : IsDiagramNorm T α χ) (hb : IsDiagramNorm T β ψ) :
    χ = ψ ↔ ∀ y, (Function.minimalPeriod T.θ.indexEquiv α : ℤ) * diagramRestriction C α y =
      (Function.minimalPeriod T.θ.indexEquiv β : ℤ) * diagramRestriction C β y := by
  simp_rw [← ha.on_fixed C, ← hb.on_fixed C]
  exact ⟨fun he _ => by rw [he], C.character_ext⟩

/-- A transformation compatible with the fixed-to-quotient map stabilizes
an orbit norm exactly when it stabilizes the restricted root. -/
theorem IsDiagramNorm.fixed_iff {α : D.I} {χ : D'.X} (ha : IsDiagramNorm T α χ)
    (σ : D'.X → D'.X) (τ : G.Y → G.Y)
    (h : ∀ y, D'.datum.toLinearMap (σ χ) (T.π (C.g y)) = D'.datum.toLinearMap χ (T.π (C.g (τ y)))) :
    σ χ = χ ↔ ∀ y, diagramRestriction C α (τ y) = diagramRestriction C α y := by
  have hd : 0 < Function.minimalPeriod T.θ.indexEquiv α :=
    Function.minimalPeriod_pos_of_mem_periodicPts (T.θ.indexEquiv.injective.mem_periodicPts α)
  constructor
  · intro he y
    have hy := h y
    rw [he, ha.on_fixed C, ha.on_fixed C] at hy
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hd.ne') hy.symm
  · intro he
    apply C.character_ext
    intro y
    rw [h, ha.on_fixed C, ha.on_fixed C, he]

/-- One representative of an indivisible restricted root. The period
condition records the two-to-one orbit map in the multipliable case. -/
structure DiagramRootOrbit (C : DiagramAmbient P H G) where
  α : D.I
  indivisible : ¬DiagramHasHalfRoot C α
  χ : D'.X
  norm : IsDiagramNorm T α χ
  period : ∀ β, (∀ y, diagramRestriction C β y = 2 * diagramRestriction C α y) →
    Function.minimalPeriod T.θ.indexEquiv α = 2 * Function.minimalPeriod T.θ.indexEquiv β

namespace DiagramRootOrbit
variable {C} (o : DiagramRootOrbit C)

def Multipliable : Prop := ∃ β, ∀ y, diagramRestriction C β y = 2 * diagramRestriction C o.α y

/-- Evaluation of the orbit sum of the dual root at the endoscopic element. -/
def dualNorm (s : D.Y →+ Additive ℂˣ) : ℂˣ :=
  (s (diagramNorm (D := D) T.θ (Function.minimalPeriod T.θ.indexEquiv o.α)
    (D.datum.coroot o.α))).toMul

open scoped Classical in
def kind (s : D.Y →+ Additive ℂˣ) : RestrictedRootCase :=
  restrictedRootCase (decide o.Multipliable) (o.dualNorm s)

theorem norm_double {β : D.I} (hd : ∀ y, diagramRestriction C β y = 2 * diagramRestriction C o.α y)
    {ψ : D'.X} (hψ : IsDiagramNorm T β ψ) : o.χ = ψ := by
  apply (o.norm.eq_iff C hψ).mpr
  intro y
  rw [hd, o.period β hd]
  push_cast
  ring

variable {K : Type} [Field K] {γ : D'.X →+ Additive Kˣ}

theorem ne_one (hr : DiagramGroupRegular C γ) : ((γ o.χ).toMul : K) ≠ 1 := by
  simpa [diagramRootSign, o.indivisible] using hr _ _ o.norm

theorem ne_neg_one (hr : DiagramGroupRegular C γ) (hm : o.Multipliable)
    (hn : ∀ β, ∃ χ, IsDiagramNorm T β χ) : ((γ o.χ).toMul : K) ≠ -1 := by
  obtain ⟨β, hβ⟩ := hm
  obtain ⟨ψ, hψ⟩ := hn β
  have hh : DiagramHasHalfRoot C β := ⟨o.α, hβ⟩
  rw [o.norm_double hβ hψ]
  simpa [diagramRootSign, hh] using hr _ _ hψ

/-- Both signs needed for the explicit term are covered by ambient regularity. -/
theorem regular (hr : DiagramGroupRegular C γ) (hn : ∀ β, ∃ χ, IsDiagramNorm T β χ)
    {L : Type*} [Field L] (j : L →+* K) {z : L} (hz : j z = ((γ o.χ).toMul : K))
    (s : D.Y →+ Additive ℂˣ) (r : RootFactor L) (hk : r.kind = o.kind s) : r.Regular z := by
  classical
  have hp : z - 1 ≠ 0 := sub_ne_zero.mpr fun he => o.ne_one hr (by rw [← hz, he, map_one])
  have hm (h : o.Multipliable) : z + 1 ≠ 0 := fun he => o.ne_neg_one hr h hn (by
    rw [← hz, add_eq_zero_iff_eq_neg.mp he, map_neg, map_one])
  unfold RootFactor.Regular
  rw [hk, kind, restrictedRootCase]
  by_cases ht : o.Multipliable
  · simp only [ht, decide_true, ↓reduceIte]
    split_ifs <;> simp [hp, hm ht]
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [hp]

/-- The signs for the linear factors, with the dual norm conditions. -/
theorem active_iff (s : D.Y →+ Additive ℂˣ) {L : Type*} [NormedField L] (r : RootFactor L)
    (hk : r.kind = o.kind s) (z : L) :
    r.active z ↔ o.dualNorm s ≠ 1 ∧
      ((z = 1 ∧ (o.Multipliable → o.dualNorm s ≠ -1)) ∨ (z = -1 ∧ o.Multipliable)) := by
  classical
  unfold RootFactor.active
  rw [hk, kind, restrictedRootCase]
  by_cases ht : o.Multipliable <;> by_cases he : o.dualNorm s = 1 <;>
    by_cases hm : o.dualNorm s = -1 <;> simp [ht, he, hm]

/-- Every active factor comes from a root of the connected centralizer.
For the negative sign this is the double of the restriction. -/
theorem active_root (hC : HasDiagramCentralizerRoots C γ)
    (hn : ∀ β, ∃ χ, IsDiagramNorm T β χ)
    (s : D.Y →+ Additive ℂˣ) {L : Type*} [NormedField L] (j : L →+* K)
    {z : L} (hz : j z = ((γ o.χ).toMul : K))
    (r : RootFactor L) (hk : r.kind = o.kind s) (ha : r.active z) :
    (z = 1 ∧ diagramRestriction C o.α ∈ Set.range G.datum.root') ∨
      (z = -1 ∧ 2 • diagramRestriction C o.α ∈ Set.range G.datum.root') := by
  rw [hC]
  rcases ((o.active_iff s r hk z).mp ha).2 with ⟨he, _⟩ | ⟨he, β, hβ⟩
  · refine Or.inl ⟨he, o.α, ⟨o.χ, o.norm, ?_⟩, rfl⟩
    rw [← hz, he, map_one]
    simp [diagramRootSign, o.indivisible]
  · obtain ⟨ψ, hψ⟩ := hn β
    refine Or.inr ⟨he, β, ⟨ψ, hψ, ?_⟩, ?_⟩
    · have hh : DiagramHasHalfRoot C β := ⟨o.α, hβ⟩
      rw [← o.norm_double hβ hψ, ← hz, he, map_neg, map_one]
      simp [diagramRootSign, hh]
    · change diagramRestriction C β = _
      ext y
      rw [hβ, LinearMap.smul_apply, two_smul, two_mul]

end DiagramRootOrbit
end Langlands.Endoscopy.Weighted
