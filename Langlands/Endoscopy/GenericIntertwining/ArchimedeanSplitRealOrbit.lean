import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSL2

/-! # Real compact product tests for the pinned Weyl matrix -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.LocalFactor.Archimedean.RealSwapGamma
  Langlands.Archimedean.RealSwapLandingRankOne Wall Wall.RealKernel Wall.RootMap
  ArchimedeanFactors _root_.MeasureTheory Filter Set
open scoped _root_.Topology Real
open private initial from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRegular
open private RealKernel.large from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
open private CotangentChart.exponent from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCotangent

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ} {x y : P.ComplexDual}
  {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

/-- Compact rotations in the image of the real split chart. -/
def realRotation : Rotation R where
  rot t := ⟨ι (rot t), p.compact _ (rot_unitary t)⟩
  cont := (ι.continuous.comp continuous_rot).subtype_mk _
  add t s := Subtype.ext ((congrArg ι (rot_add t s)).trans (map_mul ι _ _))
  periodic t := Subtype.ext (congrArg ι (rot_periodic t))

private theorem shift_turn (hw : ι sl2Weyl = w.rep) (k : R.maximalCompact) (t : ℝ) :
    (↑(k * p.compactShift hw * p.realRotation.rot t) : G) = (k * p.realRotation.rot t : R.maximalCompact).val * w.rep⁻¹ := by
  have he : (sl2Weyl : SL2.G ℝ) = rot (-(π/2)) := by
    apply Subtype.ext
    simp [sl2Weyl, rot]
  change k.val * w.rep⁻¹ * ι (rot t) = k.val * ι (rot t) * w.rep⁻¹
  rw [mul_assoc, mul_assoc, ← hw, he]
  congr 1
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul,
    ← rot_add, ← rot_add, add_comm]

private theorem turn_step (k : R.maximalCompact) (t θ : ℝ) :
    (↑(k * p.realRotation.rot (θ + (t - π / 2))) : G) =
      (k * p.realRotation.rot t : R.maximalCompact).val * ι (rot (θ - π / 2)) := by
  rw [show θ + (t - π / 2) = t + (θ - π / 2) by ring, p.realRotation.add, ← mul_assoc]
  rfl

variable {d : RealCharacterData}

private theorem turn_sign (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character) :
    ∃ m : P.zeroLeviSubgroup, (p.realRotation.rot π : G) = m ∧
      ∀ v, ℓ (σ.action m⁻¹ v) = (-1 : ℂ) ^ d.parity.val * ℓ v := by
  have hn : ‖((-1 : ℝˣ) : ℝ)‖ = 1 := by simp
  let m : P.zeroLeviSubgroup := ⟨_, b.mem (-1) hn⟩
  have hm : (p.realRotation.rot π : G) = m := congrArg ι rot_pi
  refine ⟨m, hm, ?_⟩
  have hi : m⁻¹ = m := by
    symm
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    rw [Subgroup.coe_mul, ← hm, ← Subgroup.coe_mul, ← p.realRotation.add, ← two_mul,
      ← zero_add (2 * π), p.realRotation.periodic 0, p.realRotation.zero, Subgroup.coe_one, Subgroup.coe_one]
  intro v
  rw [hi]
  have e := b.eigen (-1) hn v
  rw [d.character_eq] at e
  simpa [hd] using e

private theorem parity (k : R.maximalCompact) (U : P.normalizedInductionSmooth σ x)
    (he : ∃ m : P.zeroLeviSubgroup, (p.realRotation.rot π : G) = m ∧
      ∀ v, ℓ (σ.action m⁻¹ v) = (-1 : ℂ) ^ d.parity.val * ℓ v) (t : ℝ) :
    p.realRotation.test (σ := σ) x k ℓ (t + π) U = (-1 : ℂ) ^ d.parity.val * p.realRotation.test x k ℓ t U := by
  obtain ⟨m, hm, h⟩ := he
  change ℓ (U.val ↑(k * p.realRotation.rot (t + π))) = _ * ℓ (U.val ↑(k * p.realRotation.rot t))
  rw [p.realRotation.add, ← mul_assoc, Subgroup.coe_mul, hm,
    ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth U.property _ _ m.property, h]

private theorem turn_sign_act (hw : ι sl2Weyl = w.rep) (hd : d.exponent = 0)
    (b : SplitCompact ι σ ℓ d.character) :
    ∃ m : P.zeroLeviSubgroup, (p.realRotation.rot π : G) = m ∧
      ∀ v, ℓ ((w.act σ).action m⁻¹ v) = (-1 : ℂ) ^ d.parity.val * ℓ v := by
  obtain ⟨m, hm, he⟩ := p.turn_sign hd b
  refine ⟨m, hm, fun v => ?_⟩
  have h : w.levi m = m := by
    apply Subtype.ext
    have h' : w.rep⁻¹ * (p.realRotation.rot π : G) = (p.realRotation.rot π : G) * w.rep⁻¹ := by
      simpa only [one_mul, Subgroup.coe_mul, compactShift, Subgroup.coe_inv] using p.shift_turn hw 1 π
    rw [w.conjM, ← hm, h', mul_assoc, inv_mul_cancel, mul_one]
  change ℓ (σ.action (w.levi m⁻¹) v) = _
  rw [map_inv, h, he]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  (A : w.Continuation σ (p.quotientMeasure realStandardMeasure w))
  (B : w.inverseLift.Continuation (w.act σ) (p.quotientMeasure realStandardMeasure w.inverseLift))
  {l : ℂ → P.ComplexDual}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 1000000 in
private theorem real_forward (hw : ι sl2Weyl = w.rep) (hd : d.exponent = 0)
    (b : SplitCompact ι σ ℓ d.character) (hl : ∀ z, l z p.H = z) (k : R.maximalCompact) :
    Orbit x y (fun z => A.value (l z)) (p.realRotation.test x k ℓ) (p.realRotation.test y (k * p.compactShift hw) ℓ)
      d.parity id := by
  refine ⟨fun _ hF => p.realRotation.finite k ℓ hF, fun U _ => p.parity k U (p.turn_sign hd b), fun U _ t => ?_⟩
  obtain ⟨a, ha⟩ := RealKernel.large continuous_id Function.surjective_id
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  let j := k * p.compactShift hw * p.realRotation.rot t
  have hi := initial p realStandardMeasure hw (u := l z) (by rw [hl]; exact zero_lt_one.trans hz)
  have e := p.orbit_integral realStandardMeasure A hi U j ℓ Neg.neg (Measure.measurePreserving_neg _)
  refine ⟨fun a => ℓ (w.kernel (flatTransport σ x (l z) U) j (p.quotient w (-a))), ?_, ?_⟩
  · change ℓ ((inPicture x y (A.value (l z)) U).val j) = _
    rw [inPicture_apply, flatTransport_compact]
    exact e
  · intro θ hθ
    have hρ : P.rho p.H = 1 := by rw [p.rho realStandardMeasure, Module.finrank_self, Nat.cast_one]
    have hf := p.forward_factor hw (lower_inverse hθ) (k * p.realRotation.rot t : R.maximalCompact).val
    rw [← p.shift_turn hw, ← p.turn_step] at hf
    dsimp only [j]
    rw [p.orbit_kernel U _ _ _ _ _ _ hf (CotangentChart.exponent hθ (l z) hρ), hl,
      map_smul, smul_eq_mul]
    rfl

set_option maxHeartbeats 1000000 in
private theorem real_reverse (hw : ι sl2Weyl = w.rep) (hd : d.exponent = 0)
    (b : SplitCompact ι σ ℓ d.character) (hl : ∀ z, l z p.H = z) (k : R.maximalCompact) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (l z))))
      (p.realRotation.test y (k * p.compactShift hw) ℓ) (p.realRotation.test x k ℓ) d.parity (-id) := by
  refine ⟨fun _ hF => p.realRotation.finite (σ := w.act σ) _ ℓ hF,
    fun U _ => p.parity _ U (p.turn_sign_act hw hd b), fun U _ t => ?_⟩
  obtain ⟨a, ha⟩ := RealKernel.large (g := -id) continuous_id.neg (fun z => ⟨-z, neg_neg z⟩)
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  let j := k * p.realRotation.rot t
  have hp : w.parameter (l z) p.H = (-id : ℂ → ℂ) z := by
    change l z (w.split p.H) = -z
    rw [p.split_H hw, map_neg, hl]
  have hi := p.initial_reverse realStandardMeasure hw (ν := w.parameter (l z))
    (by rw [hp]; exact zero_lt_one.trans hz)
  have e := p.orbit_integral realStandardMeasure B hi U j ℓ Neg.neg (Measure.measurePreserving_neg _)
  refine ⟨fun a => ℓ (w.inverseLift.kernel (σ := w.act σ) (flatTransport (w.act σ) y (w.parameter (l z)) U) j
    (p.quotient w.inverseLift (-a))), ?_, ?_⟩
  · change ℓ ((inPicture y x (w.returning (B.value (w.parameter (l z)))) U).val j) = _
    rw [inPicture_apply, flatTransport_compact, w.returning_apply]
    exact e
  · intro θ hθ
    have hρ : P.rho p.H = 1 := by rw [p.rho realStandardMeasure, Module.finrank_self, Nat.cast_one]
    have ht := upper_inverse hθ
    rw [← neg_neg (Real.log (Real.sin θ))] at ht
    have hf := p.reverse_factor hw ht (k * p.realRotation.rot t : R.maximalCompact).val
    rw [← p.turn_step, ← p.shift_turn hw] at hf
    dsimp only [j]
    rw [p.orbit_kernel U _ _ _ _ _ _ hf (CotangentChart.exponent hθ (w.parameter (l z)) hρ), hp,
      map_smul, smul_eq_mul]
    rfl

set_option maxHeartbeats 1600000 in
/-- The two unnormalized products on the real split wall, with Lebesgue measure. -/
theorem real_lineTests (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (line : WeylLift.CommonLine A B (p.wallVector 1) l) :
    WeylLift.LineTests A B (signSpectrum 1 d hd) (p.wallVector 1) l := by
  have hl (z : ℂ) : l z p.H = z := by simpa [wallVector] using line.eval z
  let X := fun k => p.realRotation.test (σ := σ) (l 0) k ℓ
  let Y := fun k => p.realRotation.test (σ := w.act σ) (w.parameter (l 0)) (k * p.compactShift hw) ℓ
  have hX (U V : P.normalizedInductionSmooth σ (l 0)) (h : ∀ k, X k 0 U = X k 0 V) : U = V := by
    apply ext_compact_coefficient hP hi hℓ
    intro k
    simpa only [X, Rotation.test, LinearMap.coe_mk, AddHom.coe_mk, p.realRotation.zero, mul_one] using h k
  have hY (U V : P.normalizedInductionSmooth (w.act σ) (w.parameter (l 0)))
      (h : ∀ k, Y k 0 U = Y k 0 V) : U = V := by
    apply ext_compact_coefficient (σ := w.act σ) hP (w.act_isIrreducible hi) hℓ
    intro k
    simpa only [Y, Rotation.test, LinearMap.coe_mk, AddHom.coe_mk, p.realRotation.zero, mul_one,
      inv_mul_cancel_right] using h (k * (p.compactShift hw)⁻¹)
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hb := WeylLift.admissible_act (w := w) (hw ▸ p.compact_weyl) ha
  have hA := A.curveRegularity hu line.forward
  have hB := w.curveRegularity_returning B hu line.backward
  have he (z : ℂ) : (signSpectrum 1 d hd).density z = realPair d.parity z := by
    simpa using signSpectrum_density 1 d hd z
  have h₁ := p.real_forward (x := l 0) (y := w.parameter (l 0)) A hw hd b hl
  have h₂ := p.real_reverse (x := l 0) (y := w.parameter (l 0)) B hw hd b hl
  refine ⟨line, ⟨l 0, productTests X Y hX h₁ h₂ ha hb hA hB differentiable_id
    ⟨Complex.I, by simp⟩ he⟩, w.parameter (l 0), productTests Y X hY h₂ ?_ hb ha hB hA
      (differentiable_id.neg) ⟨Complex.I, by simp⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    rw [he, Pi.neg_apply, id_eq, realPair, realPair, neg_neg, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
