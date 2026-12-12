import Langlands.Representation.RealReductive.HarishChandraTwistIntertwiningProof
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.MatrixInvolutionTwistCompatibilityProof
import Langlands.Representation.RealReductive.TwistedCohomologyOperator
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Shimura.Unitary.DefinitePositivity

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w w₂

set_option maxHeartbeats 600000 in
/-- The matrix involution and the two ambient intertwiners determine the operator
on relative cohomology in every degree. -/
theorem complexTwistedCohomologyOperator_existsUnique {n : ℕ}
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g)
    (hDagger : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
    (hdθ : ∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (V : FrechetRepresentation.{0, w} (ComplexGroup n))
    (F : FrechetRepresentation.{0, w₂} (ComplexGroup n))
    (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V))
    (hρ : IsHarishChandraModuleOf R V ρK dρ)
    (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F))
    (hF : IsHarishChandraModuleOf R F ρF dF)
    (I : V.Space →L[ℂ] V.Space) (θF : F.Space →L[ℂ] F.Space)
    (hI : ∀ g, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I)
    (hθF : ∀ g, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF)
    (IK : harishChandraSpace R V →ₗ[ℂ] harishChandraSpace R V)
    (θFK : harishChandraSpace R F →ₗ[ℂ] harishChandraSpace R F)
    (hIK : ∀ x, (IK x : V.Space) = I (x : V.Space))
    (hθFK : ∀ x, (θFK x : F.Space) = θF (x : F.Space)) (q : ℕ) :
    ∃! T, R.IsTwistedCohomologyOperator ρK dρ ρF dF dθ (TensorProduct.map IK θFK) q T := by
  have hdag (X : MatrixAlgebra n) : R.dagger X () = star (X ()) := by
    rw [hDagger]
    exact signatureAdjoint_self_apply n _
  have hcomm (X : MatrixAlgebra n) : R.dagger (σ X) = σ (R.dagger X) := by
    funext u
    cases u
    simp only [hdag, hσ, star_mul, star_star, hJ, mul_assoc]
  obtain ⟨θK, D₀, D, hθK, hD₀, hD, hExp, h𝔨, hAd⟩ :=
    matrixInvolutionTwistCompatibility R σ σ.inverseUnits.toMonoidHom
      (fun g => by rw [hR, hR]; rfl) hcomm
  have hDiff : dθ = D.toLinearMap := by
    apply LinearMap.ext
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hz, map_smul, hdθ X (D₀ X) (hD₀ X), LieHom.coe_toLinearMap, hD]
    | add X Y hX hY => simp only [map_add, hX, hY]
  have hθθ (g : ComplexGroup n) : σ.inverseUnits (σ.inverseUnits g) = g :=
    σ.inverseUnits.symm_apply_apply g
  have hI' (g : ComplexGroup n) (x : V.Space) :
      I (V.action (σ.inverseUnits g) x) = V.action g (I x) := by
    have h := DFunLike.congr_fun (hI (σ.inverseUnits g)) x
    simpa only [ContinuousLinearMap.comp_apply, hθθ] using h
  have hθF' (g : ComplexGroup n) (x : F.Space) :
      θF (F.action (σ.inverseUnits g) x) = F.action g (θF x) := by
    have h := DFunLike.congr_fun (hθF (σ.inverseUnits g)) x
    simpa only [ContinuousLinearMap.comp_apply, hθθ] using h
  obtain ⟨hK, hL⟩ := harishChandraTwistIntertwining R σ.inverseUnits.toMonoidHom θK
    D₀.toLinearMap D.toLinearMap hθK hExp hD V ρK dρ hρ I IK hI' hIK
  obtain ⟨hFK, hFL⟩ := harishChandraTwistIntertwining R σ.inverseUnits.toMonoidHom θK
    D₀.toLinearMap D.toLinearMap hθK hExp hD F ρF dF hF θF θFK hθF' hθFK
  simp only [LieHom.coe_toLinearMap] at hL hFL
  let A := TensorProduct.map IK θFK
  have hTensorK k v : A ((ρK.tprod ρF) (θK k) v) = (ρK.tprod ρF) k (A v) := by
    change (A.comp ((ρK.tprod ρF) (θK k))) v = (((ρK.tprod ρF) k).comp A) v
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro x y
    simp only [A, LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul, hK, hFK]
  have hTensorL X v : A (lieTensorRepresentation dρ dF (D X) v) =
      lieTensorRepresentation dρ dF X (A v) := by
    change (A.comp (lieTensorRepresentation dρ dF (D X))) v =
      ((lieTensorRepresentation dρ dF X).comp A) v
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro x y
    simp only [A, LinearMap.comp_apply, lieTensorRepresentation_tmul, map_add,
      TensorProduct.map_tmul, hL, hFL]
  rw [hDiff]
  exact twistedCohomologyOperator_existsUnique R ρK dρ ρF dF θK D A h𝔨 hAd hTensorK hTensorL q

end Langlands.RealReductive
