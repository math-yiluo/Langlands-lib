import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergChart
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiberDensity

/-! # Two grades from opposite angle charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.LocalFactor.Archimedean
open _root_.MeasureTheory Filter
open ComplexKernel (SU restrict separate)
open private initial_point from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
open scoped ComplexKernel _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {x : P.ComplexDual} {y : Q.ComplexDual} {m : ℤ} {e : Fin 2} {r : SU →ₜ* R.maximalCompact}

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {g : ℂ → ℂ} {D : WallSpectrum}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 800000 in
theorem AngleChart.orbit (c : AngleChart w μ r H σ m) (A : w.Continuation σ μ)
    (hg : Continuous g) (hs : Function.Surjective g)
    (hp : ∀ z, p z H = g z) (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit x y (fun z => A.value (p z)) (restrict r x k L) (restrict r y k L) m g := by
  refine ⟨fun F _ => ?_⟩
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
theorem AngleChart.returnOrbit {J : Q.splitPart} (c : AngleChart w.inverseLift η r J (w.act σ) m)
    (B : w.inverseLift.Continuation (w.act σ) η)
    (hg : Continuous g) (hs : Function.Surjective g) (hp : ∀ z, w.parameter (p z) J = g z)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (p z))))
      (restrict r y k L) (restrict r x k L) m g := by
  refine ⟨fun F _ => ?_⟩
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
theorem AngleChart.lineTests {J : P.splitPart} (c : AngleChart w μ r J σ m)
    (c' : AngleChart w.inverseLift η r (-w.split.symm J) (w.act σ) m)
    (hw : w.rep ∈ R.maximalCompact) (he : Even (m + 1 - (e.val : ℤ))) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (line : WeylLift.CommonLine A B H p) (hg : Differentiable ℂ g)
    (hs : Function.Surjective g) (hp : ∀ z, p z J = g z)
    (hD : ∀ z, D.density z = inducedPair m.natAbs (g z / 2) * realPair e (g z)) :
    WeylLift.LineTests A B D H p := by
  let ι := R.maximalCompact × StrongDual ℂ σ.Space
  let X := fun i : ι => restrict r (σ := σ) (p 0) i.1 i.2
  let Y := fun i : ι => restrict r (σ := w.act σ) (w.parameter (p 0)) i.1 i.2
  have h₁ := fun i : ι => c.orbit (x := p 0) (y := w.parameter (p 0)) A
    hg.continuous hs hp i.1 i.2
  have hs' : Function.Surjective (-g) := by
    intro t
    obtain ⟨a, ha⟩ := hs (-t)
    exact ⟨a, by rw [Pi.neg_apply, ha, neg_neg]⟩
  have hp' (z : ℂ) : w.parameter (p z) (-w.split.symm J) = (-g) z := by
    change p z (w.split (-w.split.symm J)) = -g z
    rw [map_neg, w.split.apply_symm_apply, map_neg, hp]
  have h₂ := fun i : ι => c'.returnOrbit (x := p 0) (y := w.parameter (p 0)) B
    hg.continuous.neg hs' hp' i.1 i.2
  have hb := WeylLift.admissible_act (w := w) hw ha
  have hA := A.curveRegularity hσ line.forward
  have hB := w.curveRegularity_returning B hσ line.backward
  obtain ⟨a, ha'⟩ := hs Complex.I
  have hn : (g a).im ≠ 0 := by rw [ha', Complex.I_im]; exact one_ne_zero
  refine ⟨line, ⟨p 0, productTests X Y (fun F V h => separate r F V fun k L => h (k,L))
    h₁ h₂ he ha hb hA hB hg ⟨a, hn⟩ hD⟩, w.parameter (p 0),
    productTests Y X (fun F V h => separate r F V fun k L => h (k,L))
      h₂ ?_ he hb ha hB hA hg.neg ⟨a, by simpa using hn⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    simp only [hD, Pi.neg_apply, neg_div, inducedPair, realPair, neg_neg]
    exact congrArg₂ (· * ·) (mul_comm _ _) (mul_comm _ _)

/-- An induced real Weil plane in grade `n` and a real character in grade `2n`,
both with zero radial exponent. -/
def spectrum (n : ℕ+) (m : ℤ) (e : Fin 2) : WallSpectrum :=
  WallSpectrum.real 1 1 one_pos
    [(n, ⟨[.induced (characterOfParams m 0)], by simp [exponent, characterOfParams]⟩),
     (2 * n, RealBlocks.singleCharacter (RealJacquetFrobenius.charData e 0) rfl)]

theorem spectrum_density (n : ℕ+) (m : ℤ) (e : Fin 2) (z : ℂ) :
    (spectrum n m e).density z =
      inducedPair m.natAbs (n.val * z) * realPair e (2 * n.val * z) := by
  simp [spectrum, WallSpectrum.real, WallSpectrum.density, WallBlock.density, RealBlocks.density,
    RealBlocks.singleCharacter, realBlockDensity, RealJacquetFrobenius.charData, characterOfParams]

set_option maxHeartbeats 1000000 in
theorem AngleChart.hasLineTests (n : ℕ+) (c : AngleChart w μ r ((2 * (n.val : ℝ)) • H) σ m)
    (c' : AngleChart w.inverseLift η r (-w.split.symm ((2 * (n.val : ℝ)) • H)) (w.act σ) m)
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep ∈ R.maximalCompact) (he : Even (m + 1 - (e.val : ℤ))) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact) :
    HasLineTests w σ μ η (spectrum n m e) H := by
  have hn := c.rho
  have hH : H ≠ 0 := by intro he; simp [he] at hn
  obtain ⟨t, ht⟩ := WeylLift.exists_commonLine A B hH
  refine ⟨A, B, _, c.lineTests c' hw he hσ ha ht (g := fun z => 2 * n.val * z)
    (differentiable_const _ |>.mul differentiable_id) ?_ ?_ ?_⟩
  · intro z
    exact ⟨z / (2 * n.val), mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero))⟩
  · intro z
    rw [map_smul, ht.eval, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
  · intro z
    rw [spectrum_density, show (2 * n.val * z) / 2 = n.val * z by ring]

variable {a s : ℂ}

set_option maxHeartbeats 1200000 in
theorem AngleChart.affine (c : AngleChart w μ r H σ m)
    (c' : AngleChart w.inverseLift η r (-w.split.symm H) (w.act σ) m)
    (hw : w.rep ∈ R.maximalCompact) (he : Even (m + 1 - (e.val : ℤ))) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : A.AdmissibleMap p) (hb : B.AdmissibleMap (fun z => w.parameter (p z)))
    (hn : a ≠ 0) (hp : ∀ z, p z H / 2 = a * z + s) (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => A.value (p z)) (fun z => w.returning (B.value (w.parameter (p z))))
      (fun z => inducedPair m.natAbs (a * z + s) * realPair e (2 * (a * z + s))) := by
  let u := shift a s hn
  have hu (z : ℂ) : p z ((2 : ℝ)⁻¹ • H) = u z := by
    rw [map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, ← div_eq_inv_mul]
    exact hp z
  have ht := WeylLift.commonLine_reindex hf hb u (shift_inverse_entire a s hn) hu
  have hd (z : ℂ) : (spectrum 1 m e).density z =
      inducedPair m.natAbs (2 * z / 2) * realPair e (2 * z) := by
    rw [spectrum_density, show (2 * z / 2 : ℂ) = z by ring]
    simp
  have hl := c.lineTests c' hw he hσ ha ht (g := fun z => 2 * z)
    (differentiable_const _ |>.mul differentiable_id)
    (fun z => ⟨z / 2, mul_div_cancel₀ _ two_ne_zero⟩) (fun z => by
      have hz := ht.eval z
      rw [map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
        ← div_eq_inv_mul] at hz
      exact (div_eq_iff two_ne_zero).mp hz |>.trans (mul_comm _ _)) hd
  have hf' := hl.densityPair hw hσ ha (p := p) (shift_entire a s hn) u.bijective
    (fun z => by rw [Function.comp_apply, u.symm_apply_apply]) x y
  apply hf'.congr
  intro t
  apply Filter.Eventually.of_forall
  intro z
  simp [Function.comp_apply, spectrum_density, shift]

set_option maxHeartbeats 1000000 in
theorem AngleChart.saturated (c : AngleChart w μ r H σ m)
    (c' : AngleChart w.inverseLift η r (-w.split.symm H) (w.act σ) m)
    (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hw : w.rep ∈ R.maximalCompact) (he : Even (m + 1 - (e.val : ℤ))) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (hn : a ≠ 0) (hp : ∀ z, p z H / 2 = a * z + s) (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => A.saturatedValue hσ hf (p z))
      (fun z => w.returning (B.saturatedValue (fun g => hσ (w.levi g)) hb (w.parameter (p z))))
      (fun z => inducedPair m.natAbs (a * z + s) * realPair e (2 * (a * z + s))) := by
  have h₂ : 2 * a ≠ 0 := mul_ne_zero two_ne_zero hn
  have hu : (fun z => p z H) = shift (2 * a) (2 * s) h₂ := by
    funext z
    change p z H = 2 * a * z + 2 * s
    rw [mul_assoc, ← mul_add, ← hp]
    ring
  refine WeylLift.saturatedDensity A B hσ hf hb (hu.symm ▸ shift_entire _ _ h₂)
    (hu.symm ▸ (shift _ _ h₂).surjective) ?_
  intro t ht ht' h'
  exact c.affine c' hw he hσ ha ht ht' hn (fun z => by rw [h', hp]) x y

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
