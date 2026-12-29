import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexSL2

/-! # Complex chamber tests using one compact coefficient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.LocalFactor.Archimedean.RealSwapGamma
  Langlands.Archimedean.ComplexUnitary Wall.RootMap
  ArchimedeanFactors _root_.MeasureTheory Filter
open scoped _root_.Topology Real
open private initial_point from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {x : P.ComplexDual} {y : Q.ComplexDual} {m : ℤ} {r : SU →ₜ* R.maximalCompact}
  {ℓ : σ.Space →L[ℂ] ℂ} {d : ComplexCharacterData}

/-- The diagonal circle acts with the required weight on the given form. -/
def CircleCoefficient (r : SU →ₜ* R.maximalCompact) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ℓ : σ.Space →L[ℂ] ℂ) (m : ℤ) : Prop :=
  ∀ t : ℝ, ∃ u : P.zeroLeviSubgroup, (r (circle t) : G) = u ∧
    ∀ v, ℓ (σ.action u v) = Complex.exp (m * (t * Complex.I)) * ℓ v

theorem CircleCoefficient.of_chart {ι : SL2.G ℂ →ₜ* G} {A C : Set G}
    (p : RootMap w H ι) (h : RayChart ι A C H σ ℓ.toLinearMap d.character) :
    CircleCoefficient p.compactMap σ ℓ d.weight := by
  intro t
  let z : ℂˣ := Units.mk0 (Complex.exp (t * Complex.I)) (Complex.exp_ne_zero _)
  have hz : ‖z.val‖ = 1 := by simp [z, Complex.norm_exp]
  have he : inclusion (circle t) = sl2Diag z := by
    apply Subtype.ext
    change (circle t).val = _
    rw [circle_val]
    simp [sl2Diag, Units.val_inv_eq_inv_val, z, Complex.exp_neg]
  obtain ⟨m,hm,hσ⟩ := h.weight z hz
  refine ⟨m, (congrArg ι he).trans hm, fun v => ?_⟩
  have hv := hσ v
  rw [d.character_eq, hz, Complex.ofReal_one, div_one, Complex.one_cpow,
    mul_one] at hv
  rw [Complex.exp_int_mul]
  exact hv

theorem CircleCoefficient.act (h : CircleCoefficient r σ ℓ m) (hw : w.rep = 1) :
    CircleCoefficient r (w.act σ) ℓ m := by
  intro t
  obtain ⟨a, ha, he⟩ := h t
  refine ⟨w.levi.symm a, ha.trans ?_, fun v => ?_⟩
  · simpa [hw] using w.conjM (w.levi.symm a)
  · change ℓ (σ.action (w.levi (w.levi.symm a)) v) = _
    rw [w.levi.apply_symm_apply, he]

theorem CircleCoefficient.weight (h : CircleCoefficient r σ ℓ m) (k : R.maximalCompact)
    (F : P.normalizedInductionSmooth σ x) : Weight m (restrict r x k ℓ F) := by
  intro t s
  obtain ⟨u, hu, he⟩ := h t
  change ℓ (F.val ↑(k * r (circle t * s)⁻¹)) = _ * ℓ (F.val ↑(k * r s⁻¹))
  rw [mul_inv_rev, map_mul, ← mul_assoc, Subgroup.coe_mul, map_inv r (circle t), Subgroup.coe_inv, hu]
  change ℓ (F.val (↑(k * r s⁻¹) * (↑(u⁻¹) : G))) = _
  rw [ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ (u⁻¹).property, inv_inv, he]

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {g : ℂ → ℂ}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 800000 in
theorem PlanarChart.coefficientOrbit (c : PlanarChart w μ r H) (A : w.Continuation σ μ)
    (h : CircleCoefficient r σ ℓ m) (hg : Continuous g) (hs : Function.Surjective g)
    (hp : ∀ z, p z H / 2 = g z) (k : R.maximalCompact) :
    Orbit x y (fun z => A.value (p z)) (restrict r x k ℓ) (restrict r y k ℓ) m g := by
  refine ⟨fun F _ => h.weight k F, fun F _ => ?_⟩
  obtain ⟨a, ha⟩ := initial_point hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  have he := c.integral A (ν := p z) (by rw [hp]; exact hz.1) k ℓ F t
  rw [hp] at he
  change ℓ ((inPicture x y (A.value (p z)) F).val (k * r t⁻¹ : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, he]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
set_option maxHeartbeats 800000 in
theorem PlanarChart.returnCoefficientOrbit {J : Q.splitPart} (c : PlanarChart w.inverseLift η r J)
    (B : w.inverseLift.Continuation (w.act σ) η) (h : CircleCoefficient r (w.act σ) ℓ m)
    (hg : Continuous g) (hs : Function.Surjective g) (hp : ∀ z, w.parameter (p z) J / 2 = g z)
    (k : R.maximalCompact) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (p z))))
      (restrict r y k ℓ) (restrict r x k ℓ) m g := by
  refine ⟨fun F _ => h.weight k F, fun F _ => ?_⟩
  obtain ⟨a, ha⟩ := initial_point hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  have he := c.integral B (ν := w.parameter (p z)) (by rw [hp]; exact hz.1) k ℓ F t
  rw [hp] at he
  change ℓ ((inPicture y x (w.returning (B.value (w.parameter (p z)))) F).val
    (k * r t⁻¹ : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, w.returning_apply]
  exact he

set_option maxHeartbeats 1600000 in
theorem PlanarChart.coefficientTests (c : PlanarChart w μ r ((2 : ℝ) • H))
    (c' : PlanarChart w.inverseLift η r (-w.split.symm ((2 : ℝ) • H)))
    (hP : P.IsMinimal) (hQ : Q.IsMinimal) (hw : w.rep = 1)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hd : d.exponent = 0)
    (h : CircleCoefficient r σ ℓ d.weight) (line : WeylLift.CommonLine A B H p) :
    WeylLift.LineTests A B (angularSpectrum 1 d hd) H p := by
  let X := fun k => restrict r (σ := σ) (p 0) k ℓ
  let Y := fun k => restrict r (σ := w.act σ) (w.parameter (p 0)) k ℓ
  have hX (U V : P.normalizedInductionSmooth σ (p 0)) (h : ∀ k, X k U 1 = X k V 1) : U = V := by
    apply ext_compact_coefficient hP hi hℓ
    intro k
    simpa [X, restrict] using h k
  have hY (U V : Q.normalizedInductionSmooth (w.act σ) (w.parameter (p 0)))
      (h : ∀ k, Y k U 1 = Y k V 1) : U = V := by
    apply ext_compact_coefficient (σ := w.act σ) hQ (w.act_isIrreducible hi) hℓ
    intro k
    simpa [Y, restrict] using h k
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hb := WeylLift.admissible_act (w := w) (by rw [hw]; exact R.maximalCompact.one_mem) ha
  have hA := A.curveRegularity hu line.forward
  have hB := w.curveRegularity_returning B hu line.backward
  have he (z : ℂ) : (angularSpectrum 1 d hd).density z = inducedPair d.weight.natAbs z := by
    simpa using angularSpectrum_density 1 d hd z
  have hf (z : ℂ) : p z ((2 : ℝ) • H) / 2 = id z := by
    rw [map_smul, line.eval, Complex.real_smul, Complex.ofReal_ofNat, id_eq]; ring
  have hr (z : ℂ) : w.parameter (p z) (-w.split.symm ((2 : ℝ) • H)) / 2 = (-id : ℂ → ℂ) z := by
    change p z (w.split (-w.split.symm ((2 : ℝ) • H))) / 2 = -id z
    rw [map_neg, w.split.apply_symm_apply, map_neg, neg_div, hf]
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
    rw [he, Pi.neg_apply, id_eq, inducedPair, inducedPair, neg_neg, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
