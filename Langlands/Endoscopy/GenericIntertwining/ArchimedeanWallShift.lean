import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
import Langlands.Representation.Archimedean.RealJacquetFrobeniusProof
import Langlands.Representation.Archimedean.ComplexJacquetBorel

/-! # Rank-one unnormalized densities at shifted parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open _root_.MeasureTheory

universe u v b

/-- A root coordinate on an affine curve of inducing exponents. -/
def shift (a s : ℂ) (ha : a ≠ 0) : ℂ ≃ ℂ where
  toFun z := a * z + s
  invFun u := (u - s) / a
  left_inv z := by dsimp only; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  right_inv u := by dsimp only; rw [mul_div_cancel₀ _ ha, sub_add_cancel]

theorem shift_entire (a s : ℂ) (ha : a ≠ 0) : Differentiable ℂ (shift a s ha) :=
  ((differentiable_const _).mul differentiable_id).add (differentiable_const _)

theorem shift_inverse_entire (a s : ℂ) (ha : a ≠ 0) : Differentiable ℂ (shift a s ha).symm :=
  (differentiable_id.sub (differentiable_const _)).div_const a

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {J : w.Continuation σ μ} {K : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} {a s : ℂ}

namespace RealKernel

set_option maxHeartbeats 1000000 in
theorem CotangentChart.shifted {r : Rotation R} {e : Fin 2}
    (c : CotangentChart w μ r H) (c' : CotangentChart w.inverseLift η r (-w.split.symm H))
    (hw : w.rep = 1) (h : r.HalfTurn σ e) (hσ : σ.IsUnitary)
    (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : J.AdmissibleMap p) (hb : K.AdmissibleMap (fun z => w.parameter (p z)))
    (ha : a ≠ 0) (hp : ∀ z, p z H = a * z + s) (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => J.value (p z)) (fun z => w.returning (K.value (w.parameter (p z))))
      (fun z => realPair e (a * z + s)) := by
  let g := shift a s ha
  let χ := RealJacquetFrobenius.charData e 0
  have ht := WeylLift.commonLine_reindex hf hb g (shift_inverse_entire a s ha) (H := H) hp
  have hχ : χ.exponent = 0 := rfl
  have hd (z : ℂ) : (signSpectrum 1 χ hχ).density z = realPair e (id z) := by
    rw [signSpectrum_density]
    simp [χ, RealJacquetFrobenius.charData]
  have hl := c.lineTests c' hw h hσ hadm ht differentiable_id Function.surjective_id ht.eval hd
  have hu := hl.densityPair (hw.symm ▸ R.maximalCompact.one_mem) hσ hadm (p := p)
    (shift_entire a s ha) g.bijective (fun z => by rw [Function.comp_apply, g.symm_apply_apply]) x y
  exact hu.congr fun _ => Filter.Eventually.of_forall fun z => hd (g z)

end RealKernel

namespace ComplexKernel

set_option maxHeartbeats 1200000 in
theorem PlanarChart.shifted {r : SU →ₜ* R.maximalCompact} {m : ℤ}
    (c : PlanarChart w μ r H) (c' : PlanarChart w.inverseLift η r (-w.split.symm H))
    (hw : w.rep = 1) (h : CircleAction r σ m) (hσ : σ.IsUnitary)
    (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : J.AdmissibleMap p) (hb : K.AdmissibleMap (fun z => w.parameter (p z)))
    (ha : a ≠ 0) (hp : ∀ z, p z H / 2 = a * z + s) (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => J.value (p z)) (fun z => w.returning (K.value (w.parameter (p z))))
      (fun z => inducedPair m.natAbs (a * z + s)) := by
  let g := shift a s ha
  let χ := characterOfParams m 0
  have he (z : ℂ) : p z ((2 : ℝ)⁻¹ • H) = g z := by
    rw [map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, ← div_eq_inv_mul]
    exact hp z
  have ht := WeylLift.commonLine_reindex hf hb g (shift_inverse_entire a s ha) he
  have hχ : χ.exponent = 0 := rfl
  have hd (z : ℂ) : (angularSpectrum 1 χ hχ).density z = inducedPair m.natAbs (id z) := by
    rw [angularSpectrum_density]
    simp [χ, characterOfParams]
  have he' (z : ℂ) : (p ∘ g.symm) z H / 2 = id z := by
    rw [Function.comp_apply, hp]
    exact g.apply_symm_apply z
  have hl := c.lineTests c' hw h hσ hadm ht differentiable_id Function.surjective_id he' hd
  have hu := hl.densityPair (hw.symm ▸ R.maximalCompact.one_mem) hσ hadm (p := p)
    (shift_entire a s ha) g.bijective (fun z => by rw [Function.comp_apply, g.symm_apply_apply]) x y
  exact hu.congr fun _ => Filter.Eventually.of_forall fun z => hd (g z)

end ComplexKernel
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
