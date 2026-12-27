import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexChart
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMeasuredNormalization
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGrade

/-! # Product tests from opposite complex root charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.LocalFactor.Archimedean
open _root_.MeasureTheory Filter
open scoped Real _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {x : P.ComplexDual} {y : Q.ComplexDual} {m : ℤ} {r : SU →ₜ* R.maximalCompact}

private theorem initial_point {g : ℂ → ℂ} (hg : Continuous g) (hs : Function.Surjective g) :
    ∃ a : ℂ, ∀ᶠ z in 𝓝[≠] a, 0 < (g z).re ∧ (g z).im ≠ 0 := by
  obtain ⟨a, ha⟩ := hs (1 + Complex.I)
  have hr : 0 < (g a).re := by rw [ha]; norm_num
  have hi : (g a).im ≠ 0 := by rw [ha]; norm_num
  exact ⟨a, (((Complex.continuous_re.comp hg).continuousAt.eventually (lt_mem_nhds hr)).and
    ((Complex.continuous_im.comp hg).continuousAt.eventually_ne hi)).filter_mono nhdsWithin_le_nhds⟩

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {g : ℂ → ℂ} {D : WallSpectrum}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 800000 in
theorem PlanarChart.orbit (c : PlanarChart w μ r H) (A : w.Continuation σ μ)
    (h : CircleAction r σ m) (hg : Continuous g) (hs : Function.Surjective g)
    (hp : ∀ z, p z H / 2 = g z) (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit x y (fun z => A.value (p z)) (restrict r x k L) (restrict r y k L) m g := by
  refine ⟨fun F _ => h.weight k L F, fun F _ => ?_⟩
  obtain ⟨a, ha⟩ := initial_point hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  have he := c.integral A (ν := p z) (by rw [hp]; exact hz.1) k L F t
  rw [hp] at he
  change L ((inPicture x y (A.value (p z)) F).val (k * r t⁻¹ : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, he]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
set_option maxHeartbeats 800000 in
theorem PlanarChart.returnOrbit {J : Q.splitPart} (c : PlanarChart w.inverseLift η r J)
    (B : w.inverseLift.Continuation (w.act σ) η) (h : CircleAction r (w.act σ) m)
    (hg : Continuous g) (hs : Function.Surjective g) (hp : ∀ z, w.parameter (p z) J / 2 = g z)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (p z))))
      (restrict r y k L) (restrict r x k L) m g := by
  refine ⟨fun F _ => h.weight k L F, fun F _ => ?_⟩
  obtain ⟨a, ha⟩ := initial_point hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  have he := c.integral B (ν := w.parameter (p z)) (by rw [hp]; exact hz.1) k L F t
  rw [hp] at he
  change L ((inPicture y x (w.returning (B.value (w.parameter (p z)))) F).val
    (k * r t⁻¹ : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, w.returning_apply]
  exact he

set_option maxHeartbeats 1400000 in
theorem PlanarChart.lineTests {J : P.splitPart} (c : PlanarChart w μ r J)
    (c' : PlanarChart w.inverseLift η r (-w.split.symm J))
    (hw : w.rep = 1) (h : CircleAction r σ m) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (line : WeylLift.CommonLine A B H p) (hg : Differentiable ℂ g)
    (hs : Function.Surjective g) (hp : ∀ z, p z J / 2 = g z)
    (hD : ∀ z, D.density z = inducedPair m.natAbs (g z)) :
    WeylLift.LineTests A B D H p := by
  let ι := R.maximalCompact × StrongDual ℂ σ.Space
  let X := fun i : ι => restrict r (σ := σ) (p 0) i.1 i.2
  let Y := fun i : ι => restrict r (σ := w.act σ) (w.parameter (p 0)) i.1 i.2
  have h₁ := fun i : ι => c.orbit (x := p 0) (y := w.parameter (p 0)) A h
    hg.continuous hs hp i.1 i.2
  have hs' : Function.Surjective (-g) := by
    intro t
    obtain ⟨a, ha⟩ := hs (-t)
    exact ⟨a, by rw [Pi.neg_apply, ha, neg_neg]⟩
  have hp' (z : ℂ) : w.parameter (p z) (-w.split.symm J) / 2 = (-g) z := by
    change p z (w.split (-w.split.symm J)) / 2 = -g z
    rw [map_neg, w.split.apply_symm_apply, map_neg, neg_div, hp]
  have h₂ := fun i : ι => c'.returnOrbit (x := p 0) (y := w.parameter (p 0)) B
    (h.act hw) hg.continuous.neg hs' hp' i.1 i.2
  have hb := WeylLift.admissible_act (w := w) (by rw [hw]; exact R.maximalCompact.one_mem) ha
  have hA := A.curveRegularity hσ line.forward
  have hB := w.curveRegularity_returning B hσ line.backward
  obtain ⟨a, ha'⟩ := hs Complex.I
  have hn : (g a).im ≠ 0 := by rw [ha', Complex.I_im]; exact one_ne_zero
  refine ⟨line, ⟨p 0, productTests X Y (fun F V h => separate r F V fun k L => h (k,L))
    h₁ h₂ ha hb hA hB hg ⟨a, hn⟩ hD⟩, w.parameter (p 0),
    productTests Y X (fun F V h => separate r F V fun k L => h (k,L))
      h₂ ?_ hb ha hB hA hg.neg ⟨a, by simpa using hn⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    rw [hD, Pi.neg_apply, inducedPair, inducedPair, neg_neg, mul_comm]

set_option maxHeartbeats 800000 in
theorem PlanarChart.hasLineTests {d : ℝ} (c : PlanarChart w μ r ((2 * d) • H))
    (c' : PlanarChart w.inverseLift η r (-w.split.symm ((2 * d) • H)))
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep = 1) (h : CircleAction r σ m) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hD : ∀ z, D.density z = inducedPair m.natAbs (d * z)) :
    HasLineTests w σ μ η D H := by
  have hn := c.rho
  have hH : H ≠ 0 := by intro he; simp [he] at hn
  have hd : d ≠ 0 := by intro he; simp [he] at hn
  obtain ⟨t, ht⟩ := WeylLift.exists_commonLine A B hH
  refine ⟨A, B, _, c.lineTests c' hw h hσ ha ht (g := fun z => d * z)
    (differentiable_const _ |>.mul differentiable_id) ?_ ?_ hD⟩
  · intro z
    exact ⟨z / d, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)⟩
  · intro z
    rw [map_smul, ht.eval, Complex.real_smul]

    push_cast
    ring

/-- A single angular character for the standard complex additive character in grade `n`. -/
def angularSpectrum (n : ℕ+) (χ : ComplexCharacterData) (hχ : χ.exponent = 0) : WallSpectrum :=
  WallSpectrum.complex 1 1 one_pos [(n, ComplexBlocks.singleCharacter χ (by rw [hχ]; rfl))]

theorem angularSpectrum_density (n : ℕ+) (χ : ComplexCharacterData) (hχ : χ.exponent = 0) (z : ℂ) :
    (angularSpectrum n χ hχ).density z = inducedPair χ.weight.natAbs (n.val * z) := by
  simp [angularSpectrum, WallSpectrum.complex, WallSpectrum.density, WallBlock.density,
    ComplexBlocks.density, ComplexBlocks.singleCharacter, hχ]

theorem PlanarChart.angularTests (n : ℕ+) (χ : ComplexCharacterData) (hχ : χ.exponent = 0)
    (c : PlanarChart w μ r ((2 * (n.val : ℝ)) • H))
    (c' : PlanarChart w.inverseLift η r (-w.split.symm ((2 * (n.val : ℝ)) • H)))
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep = 1) (h : CircleAction r σ χ.weight) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact) :
    HasLineTests w σ μ η (angularSpectrum n χ hχ) H := by
  apply c.hasLineTests c' A B hw h hσ ha
  intro z
  rw [angularSpectrum_density, Complex.ofReal_natCast]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
