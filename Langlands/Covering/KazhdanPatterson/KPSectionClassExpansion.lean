import Langlands.Covering.KazhdanPatterson.KPTraceFiniteComparison

/-! # Compact trace expansions supported on regular elliptic powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global TraceFormula JacquetLanglands

variable {K : Type} [Field K] {r n : ℕ}
local notation "R" => GeneralLinear r K
local notation "C" => ConjClasses (GeneralLinear r K)

section Terms

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {σ : RationalGL K r →* G}
  {μ : Measure G} {f : G → ℂ} {t : ℂ}

/-- A finite expansion gives a sum over rational conjugacy classes. Its support
can be restricted by testing the nonzero regular elliptic terms. -/
theorem kpTraceFiniteExpansion.class_sum [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [DiscreteTopology Γ] [μ.IsMulLeftInvariant]
    (ht : kpTraceFiniteExpansion Γ σ μ f t) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (hm : ∀ x : R, IsRegularElliptic x →
      Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ))
    {S : Set C} (hs : ∀ x : R, IsRegularElliptic x →
      ∀ b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ,
        b.term f ≠ 0 → ConjClasses.mk x ∈ S) :
    ∃ v : C → ℂ, HasSum v t ∧ Function.support v ⊆ S ∧
      ∀ (x : R) (b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ),
        v (ConjClasses.mk x) = b.term f := by
  obtain ⟨m, γ, hd, he, hc, hsum⟩ := ht
  let b (j : Fin m) := (hm (γ j) (he j)).some
  refine ⟨kpTraceClassSeries γ b f, ?_, kpTraceClassSeries_support γ b f
    (fun j => hs (γ j) (he j) (b j)), kpTraceClassSeries_term hi hΓ γ b f hd hc⟩
  rw [hsum b]
  exact kpTraceClassSeries_hasSum hi hΓ γ b f hd

end Terms

local notation "X" => kpTracePowerClasses K n r

/-- Two geometric series with the linear series supported on roots of regular
elliptic powers and the cover series on regular elliptic powers themselves. -/
structure KPSectionPowerExpansion (n : ℕ) (f g : C → ℂ) (L U : ℂ) : Prop where
  linear : HasSum f L
  cover : HasSum g U
  roots : Function.support f ⊆ Set.range (kpTraceRootIndex (K := K) (n := n) (r := r))
  powers : Function.support g ⊆ Set.range (Subtype.val : kpTracePowerClasses K n r → C)

namespace KPSectionPowerExpansion

variable {f g : ConjClasses (GeneralLinear r K) → ℂ} {L U : ℂ}
  (h : KPSectionPowerExpansion n f g L U)
include h

/-- Sum both expansions over the same power classes. -/
theorem sums :
    L = ∑' Y : X, ∑' D : kpTraceRoots Y, f D.val ∧ U = ∑' Y : X, g Y.val := by
  have hf := h.linear.summable.comp_injective (kpTraceRootIndex_injective (n := n))
  constructor
  · rw [← h.linear.tsum_eq, ← kpTraceRootIndex_injective.tsum_eq h.roots]
    exact hf.tsum_sigma
  · rw [← h.cover.tsum_eq, ← Subtype.val_injective.tsum_eq h.powers]
    rfl

variable [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
include hζ

/-- Termwise matching gives the trace relation, including the root multiplicity. -/
theorem compare (d : ℂ) (hm : ∀ x : R, IsRegularElliptic (x ^ n) →
    f (ConjClasses.mk x) = d * g (ConjClasses.mk (x ^ n))) :
    L = ((n : ℂ) * d) * U := by
  rw [h.sums.1, h.sums.2, ← tsum_mul_left]
  apply tsum_congr
  intro Y
  rw [mul_assoc]
  apply kpTraceRoots.tsum_const hζ
  intro D
  obtain ⟨x, he, hp, hx⟩ := kpTraceRoots.exists_rep Y D
  rw [← he, ← hp, hm x hx]

/-- If only a single power class contributes and its linear root terms are
constant, the trace relation recovers the individual term identity. -/
theorem isolate (d : ℂ) (ht : L = ((n : ℂ) * d) * U) (Y : X)
    (hf : ∀ Z : X, Z ≠ Y → ∀ D : kpTraceRoots Z, f D.val = 0)
    (hg : ∀ Z : X, Z ≠ Y → g Z.val = 0)
    (b : ℂ) (hb : ∀ D : kpTraceRoots Y, f D.val = b) :
    b = d * g Y.val := by
  have hL : L = n * b := by
    rw [h.sums.1, tsum_eq_single Y, kpTraceRoots.tsum_const hζ Y f b hb]
    intro Z hZ
    simp only [hf Z hZ, tsum_zero]
  have hU : U = g Y.val := h.sums.2.trans (tsum_eq_single Y hg)
  rw [hL, hU, mul_assoc] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0) ht

end KPSectionPowerExpansion
end Langlands.KazhdanPatterson
