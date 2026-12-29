import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSL2

/-! # Real chamber tests using one compact coefficient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.LocalFactor.Archimedean.RealSwapGamma
  Langlands.Archimedean.RealSwapLandingRankOne Wall.RootMap
  ArchimedeanFactors _root_.MeasureTheory Filter
open scoped _root_.Topology Real
open private large from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {x : P.ComplexDual} {y : Q.ComplexDual} {e : Fin 2} {r : Rotation R}
  {ℓ : σ.Space →L[ℂ] ℂ} {d : RealCharacterData}

/-- The compact half turn acts with the required sign on the given form. -/
def HalfTurnCoefficient (r : Rotation R) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ℓ : σ.Space →L[ℂ] ℂ) (e : Fin 2) : Prop :=
  ∃ m : P.zeroLeviSubgroup, (r.rot π : G) = m ∧
    ∀ v, ℓ (σ.action m⁻¹ v) = (-1 : ℂ) ^ e.val * ℓ v

theorem HalfTurnCoefficient.of_chart {ι : SL2.G ℝ →ₜ* G} {A C : Set G}
    (p : RootMap w H ι) (h : RayChart ι A C H σ ℓ.toLinearMap d.character)
    (hd : d.exponent = 0) : HalfTurnCoefficient p.rotation σ ℓ d.parity := by
  obtain ⟨m,hm,he⟩ := h.weight (-1) (by simp)
  have ht : (p.rotation.rot π : G) = m := (congrArg ι rot_pi).trans hm
  refine ⟨m,ht,?_⟩
  have hi : m⁻¹ = m := by
    symm
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    rw [Subgroup.coe_mul, ← ht, ← Subgroup.coe_mul, ← p.rotation.add, ← two_mul,
      ← zero_add (2 * π), p.rotation.periodic 0, p.rotation.zero, Subgroup.coe_one, Subgroup.coe_one]
  intro v
  rw [hi]
  have e := he v
  rw [d.character_eq] at e
  simpa [hd] using e

theorem HalfTurnCoefficient.act (h : HalfTurnCoefficient r σ ℓ e) (hw : w.rep = 1) :
    HalfTurnCoefficient r (w.act σ) ℓ e := by
  obtain ⟨m, hm, hs⟩ := h
  refine ⟨w.levi.symm m, hm.trans ?_, fun v => ?_⟩
  · simpa [hw] using w.conjM (w.levi.symm m)
  · change ℓ (σ.action (w.levi (w.levi.symm m)⁻¹) v) = _
    rw [map_inv, w.levi.apply_symm_apply]
    exact hs v

theorem HalfTurnCoefficient.parity (h : HalfTurnCoefficient r σ ℓ e) (k : R.maximalCompact)
    (F : P.normalizedInductionSmooth σ x) (t : ℝ) :
    r.test x k ℓ (t + π) F = (-1 : ℂ) ^ e.val * r.test x k ℓ t F := by
  obtain ⟨m,hm,he⟩ := h
  change ℓ (F.val ↑(k * r.rot (t + π))) = _ * ℓ (F.val ↑(k * r.rot t))
  rw [r.add, ← mul_assoc, Subgroup.coe_mul, hm,
    ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ m.property, he]

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {g : ℂ → ℂ}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 800000 in
theorem CotangentChart.coefficientOrbit (c : CotangentChart w μ r H) (A : w.Continuation σ μ)
    (h : HalfTurnCoefficient r σ ℓ e) (hg : Continuous g) (hs : Function.Surjective g)
    (hp : ∀ z, p z H = g z) (k : R.maximalCompact) :
    Orbit x y (fun z => A.value (p z)) (r.test x k ℓ) (r.test y k ℓ) e g := by
  refine ⟨fun _ hF => r.finite k ℓ hF, fun F _ => h.parity k F, fun F _ t => ?_⟩
  obtain ⟨a, ha⟩ := large hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  obtain ⟨f, hf, hf'⟩ := c.integral A (ν := p z) (by rw [hp]; exact hz) k ℓ F t
  refine ⟨f, ?_, by simpa only [hp] using hf'⟩
  change ℓ ((inPicture x y (A.value (p z)) F).val (k * r.rot t : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, hf]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
set_option maxHeartbeats 800000 in
theorem CotangentChart.returnCoefficientOrbit {J : Q.splitPart} (c : CotangentChart w.inverseLift η r J)
    (B : w.inverseLift.Continuation (w.act σ) η) (h : HalfTurnCoefficient r (w.act σ) ℓ e)
    (hg : Continuous g) (hs : Function.Surjective g) (hp : ∀ z, w.parameter (p z) J = g z)
    (k : R.maximalCompact) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (p z))))
      (r.test y k ℓ) (r.test x k ℓ) e g := by
  refine ⟨fun _ hF => r.finite (σ := w.act σ) k ℓ hF, fun F _ => h.parity k F, fun F _ t => ?_⟩
  obtain ⟨a, ha⟩ := large hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  obtain ⟨f, hf, hf'⟩ := c.integral B (ν := w.parameter (p z)) (by rw [hp]; exact hz) k ℓ F t
  refine ⟨f, ?_, by simpa only [hp] using hf'⟩
  change ℓ ((inPicture y x (w.returning (B.value (w.parameter (p z)))) F).val
    (k * r.rot t : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, w.returning_apply]
  exact hf

set_option maxHeartbeats 1600000 in
theorem CotangentChart.coefficientTests (c : CotangentChart w μ r H)
    (c' : CotangentChart w.inverseLift η r (-w.split.symm H))
    (hP : P.IsMinimal) (hQ : Q.IsMinimal) (hw : w.rep = 1)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hd : d.exponent = 0)
    (h : HalfTurnCoefficient r σ ℓ d.parity) (line : WeylLift.CommonLine A B H p) :
    WeylLift.LineTests A B (signSpectrum 1 d hd) H p := by
  let X := fun k => r.test (σ := σ) (p 0) k ℓ
  let Y := fun k => r.test (σ := w.act σ) (w.parameter (p 0)) k ℓ
  have hX (U V : P.normalizedInductionSmooth σ (p 0)) (h : ∀ k, X k 0 U = X k 0 V) : U = V := by
    apply ext_compact_coefficient hP hi hℓ
    intro k
    simpa [X, Rotation.test, r.zero] using h k
  have hY (U V : Q.normalizedInductionSmooth (w.act σ) (w.parameter (p 0)))
      (h : ∀ k, Y k 0 U = Y k 0 V) : U = V := by
    apply ext_compact_coefficient (σ := w.act σ) hQ (w.act_isIrreducible hi) hℓ
    intro k
    simpa [Y, Rotation.test, r.zero] using h k
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hb := WeylLift.admissible_act (w := w) (by rw [hw]; exact R.maximalCompact.one_mem) ha
  have hA := A.curveRegularity hu line.forward
  have hB := w.curveRegularity_returning B hu line.backward
  have he (z : ℂ) : (signSpectrum 1 d hd).density z = realPair d.parity z := by
    simpa using signSpectrum_density 1 d hd z
  have hf (z : ℂ) : p z H = id z := by
    exact line.eval z
  have hr (z : ℂ) : w.parameter (p z) (-w.split.symm H) = (-id : ℂ → ℂ) z := by
    change p z (w.split (-w.split.symm H)) = -id z
    rw [map_neg, w.split.apply_symm_apply, map_neg, hf]
  have hs : Function.Surjective (-id : ℂ → ℂ) := fun z => ⟨-z, by simp⟩
  have h₁ := c.coefficientOrbit (x := p 0) (y := w.parameter (p 0)) A h
    continuous_id Function.surjective_id hf
  have h₂ := c'.returnCoefficientOrbit (x := p 0) (y := w.parameter (p 0)) B (h.act hw)
    continuous_id.neg hs hr
  refine ⟨line, ⟨p 0, productTests X Y hX h₁ h₂ ha hb hA hB differentiable_id
    ⟨Complex.I, by simp⟩ he⟩, w.parameter (p 0), productTests Y X hY h₂ ?_ hb ha hB hA
      (differentiable_id.neg) ⟨Complex.I, by simp⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    rw [he, Pi.neg_apply, id_eq, realPair, realPair, neg_neg, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
