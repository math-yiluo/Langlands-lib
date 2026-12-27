import Langlands.Stabilization.Ordinary.Spectral.ConstituentTransfer
import Langlands.Stabilization.Ordinary.Spectral.OrbitRows

/-! The principal stable column in a weighted comparison of proper inducing terms. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w d r p

namespace OrbitMeasure.Transfer

open LeviInputs.Level

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {N : S.Levi} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : OrbitMeasure.{v} P N X} {T : OrbitMeasure.{w} P N Y} (D : R.Transfer T)

/-- A right inverse with finite columns on the specified label sets. -/
structure Inverse where
  dual : X → Y →₀ ℂ
  pair : ∀ φ ψ, ∑ π ∈ (dual ψ).support, D.factor φ π * dual ψ π =
    if φ = ψ then 1 else 0

def HasColumns (b : X → ℂ) : Prop := ∀ π, Summable fun φ => b φ * D.factor φ π

namespace Inverse

variable {D} (I : D.Inverse)

theorem recover {b : X → ℂ} (hb : D.HasColumns b) (ψ : X) :
    ∑ π ∈ (I.dual ψ).support, D.column b π * I.dual ψ π = b ψ := by
  let u (π : Y) (φ : X) := b φ * D.factor φ π * I.dual ψ π
  have hs (π : Y) (_ : π ∈ (I.dual ψ).support) : Summable (u π) := (hb π).mul_right _
  calc
    _ = ∑ π ∈ (I.dual ψ).support, ∑' φ, u π φ := by
      apply Finset.sum_congr rfl
      intro π _
      simp only [u, column, tsum_mul_right]
    _ = ∑' φ, ∑ π ∈ (I.dual ψ).support, u π φ := (Summable.tsum_finsetSum hs).symm
    _ = ∑' φ, b φ * (if φ = ψ then 1 else 0) := by
      refine tsum_congr fun φ => ?_
      simp only [u, mul_assoc, ← Finset.mul_sum, I.pair]
    _ = b ψ := by simp

include I in
theorem unique {b b' : X → ℂ} (hb : D.HasColumns b) (hb' : D.HasColumns b')
    (he : ∀ π, D.column b π = D.column b' π) : b = b' := by
  funext ψ
  rw [← I.recover hb ψ, ← I.recover hb' ψ]
  simp only [he]

end Inverse
end OrbitMeasure.Transfer

namespace OrbitRows

attribute [local instance] OrbitRows.rep

variable {F : Type} [Field F] [NumberField F] (A : OrbitRows.{d,r,p,v,w} F)

/-- Discrete coefficients and weights on stable proper branches, before
transfer. The index of a branch includes its relative twist. -/
structure Induction where
  parts : A.representations.Constituents
  disc : ∀ j, A.Φ j → ℂ
  weight : ∀ j, (A.stable j).Sources → ℂ

namespace Induction

variable {A} (H : A.Induction)

def discrete (π : A.Label) : ℂ :=
  ∑ᶠ j, A.weight j * (A.matrix j).column (H.disc j) π

def onLevi (a : A.representations.Sources) : ℂ :=
  ∑ᶠ j, A.weight j * (A.matrix j).onLevi (H.weight j) a

def predicted (j : A.Datum) (φ : A.Φ j) : ℂ :=
  H.disc j φ + (A.stable j).stableProper (H.weight j) φ

/-- Convergence of discrete columns and the proper transpose arrays,
and compatibility of each transfer matrix with induction. -/
structure Compatible : Prop where
  discrete : ∀ j, (A.matrix j).HasColumns (H.disc j)
  induces : ∀ j π, (A.matrix j).Induces H.parts π
  absolute : ∀ j π, (A.matrix j).Absolute H.parts (H.weight j) π

namespace Compatible

variable {H} (h : H.Compatible)
include h

theorem column (j : A.Datum) (π : A.Label) :
    HasSum (fun φ => H.predicted j φ * (A.matrix j).factor φ π)
      ((A.matrix j).column (H.disc j) π +
        H.parts.proper ((A.matrix j).onLevi (H.weight j)) π) := by
  simp only [predicted, add_mul]
  exact (h.discrete j π).hasSum.add
    ((A.matrix j).hasSum H.parts _ π (h.induces j π) (h.absolute j π))

private theorem proper_summable (j : A.Datum) (π : A.Label) :
    Summable fun b : H.parts.Copies π => A.system.weight A.levi b.1.1.val *
      (A.matrix j).onLevi (H.weight j) ⟨b.1,b.2.1⟩ := by
  have hs := h.absolute j π
  unfold OrbitMeasure.Transfer.Absolute at hs
  refine hs.sigma.congr fun b => ?_
  rw [OrbitMeasure.Transfer.onLevi, ← tsum_mul_left]
  exact tsum_congr fun i => mul_assoc _ _ _

theorem proper_sum (π : A.Label) :
    H.parts.proper H.onLevi π =
      ∑ᶠ j, A.weight j * H.parts.proper ((A.matrix j).onLevi (H.weight j)) π := by
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  let u (j : A.Datum) (b : H.parts.Copies π) :=
    A.weight j * (A.system.weight A.levi b.1.1.val * (A.matrix j).onLevi (H.weight j) ⟨b.1,b.2.1⟩)
  have hs (j : A.Datum) (_ : j ∈ Finset.univ) : Summable (u j) :=
    (h.proper_summable j π).mul_left _
  calc
    _ = ∑' b, ∑ j, u j b := by
      refine tsum_congr fun b => ?_
      rw [onLevi, finsum_eq_sum_of_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ∑ j, ∑' b, u j b := Summable.tsum_finsetSum hs
    _ = _ := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u, OrbitMeasure.Constituents.proper, tsum_mul_left]

theorem assembly (π : A.Label) :
    (∑ᶠ j, A.weight j * (A.matrix j).column (H.predicted j) π) =
      H.discrete π + H.parts.proper H.onLevi π := by
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  rw [h.proper_sum π, Induction.discrete]
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← (h.column j π).tsum_eq]
  rfl

/-- With all the stable comparisons in hand the weighted target comparison follows. -/
theorem comparison (lower : ∀ j, A.coeff j = H.predicted j) (π : A.Label) :
    A.coefficient π - H.discrete π = H.parts.proper H.onLevi π := by
  rw [sub_eq_iff_eq_add', ← h.assembly π, coefficient]
  exact finsum_congr fun j => by rw [lower]

/-- All rows except one are already known. A nonzero weight and (5.8)
make comparison at the target equivalent to the remaining stable comparison. -/
theorem principal_iff (p : A.Datum) (hp : A.weight p ≠ 0)
    (I : (A.matrix p).Inverse) (hf : (A.matrix p).HasColumns (A.coeff p))
    (lower : ∀ j, j ≠ p → A.coeff j = H.predicted j) :
    (∀ π, A.coefficient π - H.discrete π = H.parts.proper H.onLevi π) ↔
      A.coeff p = H.predicted p := by
  constructor
  · intro he
    refine I.unique hf (fun π => (h.column p π).summable) fun π => ?_
    apply mul_left_cancel₀ hp
    have ha := (sub_eq_iff_eq_add'.mp (he π)).trans (h.assembly π).symm
    let := A.finiteDatum
    let := Fintype.ofFinite A.Datum
    let f (j : A.Datum) := A.weight j * (A.matrix j).column (A.coeff j) π
    let g (j : A.Datum) := A.weight j * (A.matrix j).column (H.predicted j) π
    have hs : ∑ j, f j = ∑ j, g j := by
      simpa only [coefficient, finsum_eq_sum_of_fintype] using ha
    have ht : ∑ j ∈ Finset.univ.erase p, f j = ∑ j ∈ Finset.univ.erase p, g j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [f, g, lower j (Finset.mem_erase.mp hj).1]
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ p),
      ← Finset.sum_erase_add _ g (Finset.mem_univ p), ht] at hs
    exact add_left_cancel hs
  · intro he
    apply h.comparison
    intro j
    by_cases hj : j = p
    · exact hj ▸ he
    · exact lower j hj

end Compatible
end Induction
end OrbitRows
end Langlands.Stabilization.Ordinary.Spectral
