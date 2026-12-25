import Langlands.Endoscopy.Generic.SignedDescent
import Langlands.Endoscopy.Generic.SpectralNeighborhoodProof
import Langlands.Endoscopy.Generic.InvolutionDescentProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Descent and fibers for the signed twist on general linear groups -/

noncomputable section
open MeasureTheory Topology Polynomial
open scoped Matrix
namespace Langlands.Endoscopy.Generic
open Shimura.KottwitzDual BaseChange
universe h

namespace SignedDescent
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (n : ℕ)

private theorem adj_one : signedAdjoint σ n 1 = 1 := by
  change signedAntidiagonal n E * (σ.mapMatrix 1)ᵀ * (signedAntidiagonal n E)ᵀ = 1
  rw [map_one, Matrix.transpose_one, mul_one, signedAntidiagonal_mul_transpose]

private theorem adj_mul (a b : Matrix (Fin n) (Fin n) E) :
    signedAdjoint σ n (a*b) = signedAdjoint σ n b * signedAdjoint σ n a := by
  let J := signedAntidiagonal n E
  change J * (σ.mapMatrix (a*b))ᵀ * Jᵀ = J * (σ.mapMatrix b)ᵀ * Jᵀ * (J * (σ.mapMatrix a)ᵀ * Jᵀ)
  have ht : Jᵀ * J = 1 := signedAntidiagonal_transpose_mul _ _
  rw [map_mul, Matrix.transpose_mul, ← mul_assoc _ (J * _), ← mul_assoc _ J,
    mul_assoc _ Jᵀ J, ht, mul_one]
  simp only [mul_assoc]

private theorem adj_involutive (hσ : σ * σ = 1) : Function.Involutive (signedAdjoint σ n) := by
  let J := signedAntidiagonal n E
  have hJ : σ.mapMatrix J = J := by
    ext i j
    change σ (signedAntidiagonal n E i j) = _
    simp [J, signedAntidiagonal, apply_ite σ]
  have ht (x : Matrix (Fin n) (Fin n) E) : σ.mapMatrix xᵀ = (σ.mapMatrix x)ᵀ := rfl
  have hc : J * Jᵀ = 1 := signedAntidiagonal_mul_transpose _ _
  intro a
  have hx : σ.mapMatrix (σ.mapMatrix a) = a := by
    ext i j
    change (σ * σ) (a i j) = a i j
    rw [hσ]
    rfl
  have hcomm : J * J * a = a * (J * J) := by
    rw [show J * J = _ from signedAntidiagonal_mul_self n E]
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq
  change J * (σ.mapMatrix (J * (σ.mapMatrix a)ᵀ * Jᵀ))ᵀ * Jᵀ = a
  rw [map_mul, map_mul, ht, ht, hJ, hx, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, ← mul_assoc J J,
    ← mul_assoc (J * J) a, hcomm, mul_assoc a, mul_assoc J J, hc, mul_one,
    mul_assoc a, hc, mul_one]

private theorem adj_twist (hσ : σ * σ = 1) (g : GeneralLinear n E) :
    signedAdjoint σ n g.val = ((glTwist σ n hσ g)⁻¹).val := by
  rw [← map_inv, glTwist_apply, map_inv, map_inv]
  rfl

private theorem openUnits (K A : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [NormedRing A] [NormedAlgebra K A] [FiniteDimensional K A] :
    IsOpenEmbedding (Units.coeHom A) := by
  let _ := FiniteDimensional.complete K A
  exact Units.isOpenEmbedding_val

end SignedDescent

open scoped _root_.Matrix.Norms.Operator
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open SignedDescent in
set_option maxHeartbeats 800000 in
theorem signedDescent : SignedDescentStatement.{h} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ σ hσ n G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ H _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ ι hi hf
  let A := Matrix (Fin n) (Fin n) E
  let _ : FiniteDimensional F A := FiniteDimensional.trans F E A
  let ρ : G →* A := Units.coeHom A
  have hr : IsOpenEmbedding ρ := openUnits F A
  let K := AlgebraicClosure F
  let _ : NormedField K := spectralNorm.normedField F K
  let _ : NormedAlgebra F K := spectralNorm.normedAlgebra F K
  let _ : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := F) (L := K))
  let l := Algebra.leftMulMatrix (Module.finBasis F A)
  let r := l.toMonoidHom.comp (ρ.comp ι)
  have hc : Continuous r := l.toLinearMap.continuous_of_finiteDimensional.comp
    (hr.continuous.comp hi.continuous)
  have h2 : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr two_ne_zero
  obtain ⟨V,hv,hv',h1,hU,hs⟩ := spectralNeighborhood.{h,0,0,0} r hc _ h2
  refine ⟨V,hv,hv',h1,?_,?_⟩
  · intro m hm
    apply hU
    change IsNilpotent (l (ι m).val - 1)
    rw [← map_one l, ← map_sub]
    exact hm.map l
  · exact involutionDescent μ ν θ ι V K ρ (signedAdjoint σ n) hr hi hf (adj_one σ n)
      (adj_mul σ n) (adj_involutive σ n hσ) (adj_twist σ n hσ) hv hv' (hs K)

end Langlands.Endoscopy.Generic
