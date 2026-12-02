import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Compact norm cutoffs on quotients of unit groups -/

noncomputable section

namespace Langlands.QuotientIntegration

open Set

universe u

variable {A : Type u} [NormedRing A]

/-- The cutoff bounds the norm of the unit and the norm of its inverse. -/
def unitNormCutoff (r : ℝ) : Set Aˣ :=
  {g | max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖ ≤ r}

private theorem continuous_unitNorm :
    Continuous (fun g : Aˣ => max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖) :=
  Units.continuous_val.norm.max Units.continuous_coe_inv.norm

private theorem isCompact_unitNormCutoff [ProperSpace A] (r : ℝ) :
    IsCompact (unitNormCutoff (A := A) r) := by
  let B := Metric.closedBall (0 : A) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hprod := hB.prod (hB.image MulOpposite.continuous_op)
  have hEq : unitNormCutoff (A := A) r = Units.embedProduct A ⁻¹' (B ×ˢ (MulOpposite.op '' B)) := by
    ext g
    simp [unitNormCutoff, B, Units.embedProduct]
  rw [hEq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hprod

/-- The images of the integer-radius cutoffs give a compact exhaustion of a unit coset space. -/
def unitQuotientNormExhaustion [ProperSpace A] (H : Subgroup Aˣ) :
    CompactExhaustion (Aˣ ⧸ H) where
  toFun n := QuotientGroup.mk '' unitNormCutoff n
  isCompact' n := (isCompact_unitNormCutoff n).image QuotientGroup.continuous_mk
  subset_interior_succ' := by
    intro n q hq
    obtain ⟨g, hg, rfl⟩ := hq
    let U := {x : Aˣ | max ‖(x : A)‖ ‖((x⁻¹ : Aˣ) : A)‖ < ((n + 1 : ℕ) : ℝ)}
    have hU : IsOpen U := isOpen_lt continuous_unitNorm continuous_const
    have hUq : IsOpen (QuotientGroup.mk '' U : Set (Aˣ ⧸ H)) := QuotientGroup.isOpenMap_coe _ hU
    have hSub : U ⊆ unitNormCutoff (A := A) (n + 1 : ℕ) := by
      intro x hx
      simpa only [unitNormCutoff, mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using
        le_of_lt (show max ‖(x : A)‖ ‖((x⁻¹ : Aˣ) : A)‖ < ((n + 1 : ℕ) : ℝ) from hx)
    apply interior_maximal (image_mono hSub) hUq
    refine ⟨g, ?_, rfl⟩
    change max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖ < ((n + 1 : ℕ) : ℝ)
    exact (show max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖ ≤ (n : ℝ) from hg).trans_lt
      (Nat.cast_lt.mpr n.lt_succ_self)
  iUnion_eq' := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖)
    exact mem_iUnion.mpr ⟨n, g, hn.le, rfl⟩

/-- Each compact set of cosets lies in the image of a single unit norm cutoff. -/
def UnitQuotientNormCutoffStatement (A : Type u) [NormedRing A] [ProperSpace A] : Prop :=
  ∀ (H : Subgroup Aˣ) (K : Set (Aˣ ⧸ H)), IsCompact K →
    ∃ (n : ℕ), K ⊆ QuotientGroup.mk '' unitNormCutoff n

theorem unitQuotientNormCutoff [ProperSpace A] : UnitQuotientNormCutoffStatement A :=
  fun H _ hK => (unitQuotientNormExhaustion H).exists_superset_of_isCompact hK

end Langlands.QuotientIntegration
