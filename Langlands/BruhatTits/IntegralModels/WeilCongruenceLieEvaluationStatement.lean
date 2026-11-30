import Langlands.BruhatTits.IntegralModels.WeilCongruenceLie
import Langlands.GroupScheme.IntegralModel.CongruenceLie

/-! # The coefficient formula for the Weil congruence–Lie map -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.BruhatTits.IntegralModels.WeilCongruence

/-- **The congruence–Lie map of a Weil congruence model on coefficients**
(Kaletha–Prasad Proposition A.5.19(3), Remark A.5.20 and Example A.5.21, for the
congruence model of a multiplicative Weil restriction).

Let `A` be a local principal ideal domain with fraction field `K` and maximal ideal
`𝔪`, `C` a finite free commutative `A`-algebra, `J` an ideal of `C` containing the
image of a nonzero `a ∈ A`, and `e : K ⊗[A] C ≃ₐ[K] B` onto a finite commutative
`K`-algebra `B`; let `M = integralModel A K J B e a ha hJ` be the congruence model of
`Res_{B/K} 𝔾_m`. Let `0 < n ≤ m ≤ 2n`, `b ∈ 𝔪^n`, and let `X` be a tangent vector of
`M` whose ideal coordinate `lieIdealEquiv A J X` is `j ∈ J`. Then every level-`n`
congruence point `g` of `M` whose coefficient in `B` is `1 + b • e(1 ⊗ j)` is sent
by the congruence–Lie homomorphism `M.congruenceLieHom` to the class of
`b • M.lieMap X` in the Lie-lattice quotient `M.congruenceLieQuotient n m`. -/
def CongruenceLieEvaluationStatement : Prop :=
  ∀ (A K : Type u) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (C : Type u) [CommRing C] [Algebra A C] [Module.Finite A C] [Module.Free A C]
    (J : Ideal C) (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B]
    (e : K ⊗[A] C ≃ₐ[K] B) (a : A) (ha : a ≠ 0) (hJ : algebraMap A C a ∈ J)
    (n m : ℕ+) (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (b : A) (hb : b ∈ IsLocalRing.maximalIdeal A ^ (n : ℕ)) (j : C)
    (X : IntegralModel.LieModule (integralModel A K J B e a ha hJ)),
    (lieIdealEquiv A J X : C) = j →
    ∀ g : (integralModel A K J B e a ha hJ).congruenceSubgroupAt n,
      (WeilGm.rationalUnitsEquiv K B g.val : B) = 1 + algebraMap A K b • e (1 ⊗ₜ j) →
      (integralModel A K J B e a ha hJ).congruenceLieHom (group_smooth A J) h hm g =
        Multiplicative.ofAdd (Submodule.Quotient.mk
          ⟨b • (integralModel A K J B e a ha hJ).lieMap X,
            Submodule.smul_mem_smul hb ⟨X, rfl⟩⟩)

end Langlands.BruhatTits.IntegralModels.WeilCongruence
