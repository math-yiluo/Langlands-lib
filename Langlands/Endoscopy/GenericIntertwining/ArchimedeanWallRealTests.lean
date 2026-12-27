import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCotangent
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMeasuredNormalization
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGrade

/-! # Product tests from two real cotangent charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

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
  {x : P.ComplexDual} {y : Q.ComplexDual} {e : Fin 2} {r : Rotation R}

/-- With identity representative, the half turn acts by the same sign in both chambers. -/
theorem Rotation.HalfTurn.act (h : r.HalfTurn σ e) (hw : w.rep = 1) :
    r.HalfTurn (w.act σ) e := by
  obtain ⟨m, hm, hs⟩ := h
  refine ⟨w.levi.symm m, hm.trans ?_, fun v => ?_⟩
  · simpa [hw] using w.conjM (w.levi.symm m)
  · change σ.action (w.levi (w.levi.symm m)⁻¹) v = _
    rw [map_inv, w.levi.apply_symm_apply]
    exact hs v

private theorem large {g : ℂ → ℂ} (hg : Continuous g) (hs : Function.Surjective g) :
    ∃ a : ℂ, ∀ᶠ z in 𝓝[≠] a, 1 < (g z).re := by
  obtain ⟨a, ha⟩ := hs 2
  exact ⟨a, ((Complex.continuous_re.comp hg).continuousAt.eventually
    (lt_mem_nhds (show 1 < (g a).re by rw [ha]; norm_num))).filter_mono nhdsWithin_le_nhds⟩

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {g : ℂ → ℂ} {D : WallSpectrum}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 800000 in
theorem CotangentChart.orbit (c : CotangentChart w μ r H) (A : w.Continuation σ μ)
    (h : r.HalfTurn σ e) (hg : Continuous g) (hs : Function.Surjective g)
    (hp : ∀ z, p z H = g z) (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit x y (fun z => A.value (p z)) (r.test x k L) (r.test y k L) e g := by
  refine ⟨fun _ hF => r.finite k L hF, fun F _ => h.parity k L F, fun F _ t => ?_⟩
  obtain ⟨a, ha⟩ := large hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  obtain ⟨f, hf, hf'⟩ := c.integral A (ν := p z) (by rw [hp]; exact hz) k L F t
  refine ⟨f, ?_, by simpa only [hp] using hf'⟩
  change L ((inPicture x y (A.value (p z)) F).val (k * r.rot t : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, hf]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
set_option maxHeartbeats 800000 in
theorem CotangentChart.returnOrbit {J : Q.splitPart} (c : CotangentChart w.inverseLift η r J)
    (B : w.inverseLift.Continuation (w.act σ) η) (h : r.HalfTurn (w.act σ) e)
    (hg : Continuous g) (hs : Function.Surjective g) (hp : ∀ z, w.parameter (p z) J = g z)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (p z))))
      (r.test y k L) (r.test x k L) e g := by
  refine ⟨fun _ hF => r.finite (σ := w.act σ) k L hF, fun F _ => h.parity k L F, fun F _ t => ?_⟩
  obtain ⟨a, ha⟩ := large hg hs
  refine ⟨a, ha.frequently.mono fun z hz => ⟨zero_lt_one.trans hz, ?_⟩⟩
  obtain ⟨f, hf, hf'⟩ := c.integral B (ν := w.parameter (p z)) (by rw [hp]; exact hz) k L F t
  refine ⟨f, ?_, by simpa only [hp] using hf'⟩
  change L ((inPicture y x (w.returning (B.value (w.parameter (p z)))) F).val
    (k * r.rot t : R.maximalCompact)) = _
  rw [inPicture_apply, flatTransport_compact, w.returning_apply]
  exact hf

set_option maxHeartbeats 1400000 in
theorem CotangentChart.lineTests {J : P.splitPart} (c : CotangentChart w μ r J)
    (c' : CotangentChart w.inverseLift η r (-w.split.symm J))
    (hw : w.rep = 1) (h : r.HalfTurn σ e) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (line : WeylLift.CommonLine A B H p) (hg : Differentiable ℂ g)
    (hs : Function.Surjective g) (hp : ∀ z, p z J = g z)
    (hD : ∀ z, D.density z = realPair e (g z)) :
    WeylLift.LineTests A B D H p := by
  let ι := R.maximalCompact × StrongDual ℂ σ.Space
  let X := fun i : ι => r.test (σ := σ) (p 0) i.1 i.2
  let Y := fun i : ι => r.test (σ := w.act σ) (w.parameter (p 0)) i.1 i.2
  have h₁ := fun i : ι => c.orbit (x := p 0) (y := w.parameter (p 0)) A h
    hg.continuous hs hp i.1 i.2
  have hs' : Function.Surjective (-g) := by
    intro t
    obtain ⟨a, ha⟩ := hs (-t)
    exact ⟨a, by rw [Pi.neg_apply, ha, neg_neg]⟩
  have hp' (z : ℂ) : w.parameter (p z) (-w.split.symm J) = (-g) z := by
    change p z (w.split (-w.split.symm J)) = -g z
    rw [map_neg, w.split.apply_symm_apply, map_neg, hp]
  have h₂ := fun i : ι => c'.returnOrbit (x := p 0) (y := w.parameter (p 0)) B
    (h.act hw) hg.continuous.neg hs' hp' i.1 i.2
  have hb := WeylLift.admissible_act (w := w) (by rw [hw]; exact R.maximalCompact.one_mem) ha
  have hA := A.curveRegularity hσ line.forward
  have hB := w.curveRegularity_returning B hσ line.backward
  obtain ⟨a, ha'⟩ := hs Complex.I
  have hn : (g a).im ≠ 0 := by rw [ha', Complex.I_im]; exact one_ne_zero
  refine ⟨line, ⟨p 0, productTests X Y (fun F V h => r.separate F V fun k L => h (k,L))
    h₁ h₂ ha hb hA hB hg ⟨a, hn⟩ hD⟩, w.parameter (p 0),
    productTests Y X (fun F V h => r.separate F V fun k L => h (k,L))
      h₂ ?_ hb ha hB hA hg.neg ⟨a, by simpa using hn⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    rw [hD, Pi.neg_apply, realPair, realPair, neg_neg, mul_comm]

set_option maxHeartbeats 800000 in
theorem CotangentChart.hasLineTests {d : ℝ} (c : CotangentChart w μ r (d • H))
    (c' : CotangentChart w.inverseLift η r (-w.split.symm (d • H)))
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep = 1) (h : r.HalfTurn σ e) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hD : ∀ z, D.density z = realPair e (d * z)) :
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

/-- A single real character with trivial radial exponent in positive grade `n`,
with the standard additive character and volume. -/
def signSpectrum (n : ℕ+) (χ : RealCharacterData) (hχ : χ.exponent = 0) : WallSpectrum :=
  WallSpectrum.real 1 1 one_pos [(n, RealBlocks.singleCharacter χ (by rw [hχ]; rfl))]

theorem signSpectrum_density (n : ℕ+) (χ : RealCharacterData) (hχ : χ.exponent = 0) (z : ℂ) :
    (signSpectrum n χ hχ).density z = realPair χ.parity (n.val * z) := by
  simp [signSpectrum, WallSpectrum.real, WallSpectrum.density, WallBlock.density,
    RealBlocks.density, RealBlocks.singleCharacter, realBlockDensity, hχ]

theorem CotangentChart.signTests (n : ℕ+) (χ : RealCharacterData) (hχ : χ.exponent = 0)
    (c : CotangentChart w μ r ((n.val : ℝ) • H))
    (c' : CotangentChart w.inverseLift η r (-w.split.symm ((n.val : ℝ) • H)))
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep = 1) (h : r.HalfTurn σ χ.parity) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact) :
    HasLineTests w σ μ η (signSpectrum n χ hχ) H := by
  apply c.hasLineTests c' A B hw h hσ ha
  intro z
  rw [signSpectrum_density, Complex.ofReal_natCast]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
