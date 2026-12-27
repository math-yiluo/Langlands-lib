import Langlands.Stabilization.Ordinary.Spectral.PrincipalColumns
import Langlands.Stabilization.Ordinary.Spectral.OutsideRestriction

/-! Restriction of the weighted column comparison and support of its principal term. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

open LeviInputs.Level
attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe d r p v w u z
variable {F : Type} [Field F] [NumberField F] {A : OrbitRows.{d,r,p,v,w} F}
    (H : A.Induction)

theorem Compatible.summable {H : A.Induction} (h : H.Compatible) (π : A.Label) :
    Summable fun b : H.parts.Copies π =>
      A.system.weight A.levi b.1.1.val * H.onLevi ⟨b.1,b.2.1⟩ := by
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  let u (j : A.Datum) (b : H.parts.Copies π) :=
    A.system.weight A.levi b.1.1.val * (A.matrix j).onLevi (H.weight j) ⟨b.1,b.2.1⟩
  have hs (j : A.Datum) : Summable (u j) := by
    have ha := h.absolute j π
    unfold OrbitMeasure.Transfer.Absolute at ha
    refine ha.sigma.congr fun b => ?_
    dsimp only [u]
    rw [OrbitMeasure.Transfer.onLevi, ← tsum_mul_left]
    exact tsum_congr fun i => mul_assoc _ _ _
  have ht : HasSum (fun b => ∑ j, A.weight j * u j b)
      (∑ j, A.weight j * ∑' b, u j b) :=
    hasSum_sum fun j _ => (hs j).hasSum.mul_left (A.weight j)
  refine ht.summable.congr fun b => ?_
  rw [onLevi, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {t : ℝ} {G : GlobalLabels.{u} A.families t} (D : OutsideData G)

/-- Discrete comparisons at the target and the proper Levis. The
identification of the transferred weights with the outside sums is separate. -/
structure RestrictionData where
  extension : OrbitMeasure.Extension H.parts
  outside : OrbitMeasure.Outside.{w,z} A.representations
  agrees : extension.Agreement outside D
  diagonal : ∀ π, H.discrete (extension.embed π) = InducingSum.diagonal G A.levi π
  extra : ∀ y, y ∉ range extension.embed → H.discrete y = 0

namespace RestrictionData

variable {H D} (R : H.RestrictionData D)

/-- Equality with the ordinary coefficient extended by zero. -/
def EqualOnLabels : Prop :=
  (∀ π, A.coefficient (R.extension.embed π) = spectralCoefficient D A.levi π) ∧
    ∀ y, y ∉ range R.extension.embed → A.coefficient y = 0

variable (h : H.Compatible) (hw : H.onLevi = R.outside.weight)
include h hw

theorem ordinary_summable (π : A.level.Rep A.levi) :
    Summable (InducingSum.proper D A.levi π).row := by
  have hs := h.summable (R.extension.embed π)
  rw [hw] at hs
  have ht := hs.comp_injective (R.extension.copies π).injective
  refine ((OrbitMeasure.OrdinaryParts.copies A.families A.levi π).summable_iff
    (f := (InducingSum.proper D A.levi π).row)).mp ?_
  refine ht.congr fun b => ?_
  exact congrArg (A.system.weight A.levi b.1.1.val * ·) (R.agrees.weight b.1 b.2.1)

theorem comparison_iff :
    (∀ y, A.coefficient y - H.discrete y = H.parts.proper H.onLevi y) ↔
      R.EqualOnLabels := by
  have hproper (π : A.level.Rep A.levi) := R.agrees.proper π (R.ordinary_summable h hw π)
  rw [hw]
  constructor
  · intro he
    constructor
    · intro π
      have he' := he (R.extension.embed π)
      rw [R.diagonal, hproper] at he'
      simpa only [sub_add_cancel] using congrArg (· + InducingSum.diagonal G A.levi π) he'
    · intro y hy
      simpa only [R.extra y hy, sub_zero, R.agrees.off hy] using he y
  · intro he y
    by_cases hy : y ∈ range R.extension.embed
    · obtain ⟨π,rfl⟩ := hy
      rw [he.1, R.diagonal, hproper]
    · rw [he.2 y hy, R.extra y hy, R.agrees.off hy, sub_zero]

theorem comparison (lower : ∀ j, A.coeff j = H.predicted j) : R.EqualOnLabels :=
  (R.comparison_iff h hw).mp (h.comparison lower)

theorem principal (p : A.Datum) (hp : A.weight p ≠ 0) (I : (A.matrix p).Inverse)
    (hf : (A.matrix p).HasColumns (A.coeff p))
    (lower : ∀ j, j ≠ p → A.coeff j = H.predicted j) :
    R.EqualOnLabels ↔ A.coeff p = H.predicted p :=
  (R.comparison_iff h hw).symm.trans (h.principal_iff p hp I hf lower)

theorem principal_support (p : A.Datum) (hp : A.weight p ≠ 0) (I : (A.matrix p).Inverse)
    (hf : (A.matrix p).HasColumns (A.coeff p))
    (lower : ∀ j, j ≠ p → A.coeff j = H.predicted j)
    (he : R.EqualOnLabels) {s : Set (A.Φ p)} (hd : Function.support (H.disc p) ⊆ s)
    (hi : ∀ a, H.weight p a ≠ 0 → (A.stable p).inducedLabel a ∈ s) :
    Function.support (A.coeff p) ⊆ s := by
  intro φ hφ
  by_contra hn
  have hz : H.disc p φ = 0 := by
    by_contra hne
    exact hn (hd hne)
  apply hφ
  rw [(R.principal h hw p hp I hf lower).mp he, predicted, hz,
    (A.stable p).stableProper_zero _ hi hn, zero_add]

end RestrictionData
end Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction
