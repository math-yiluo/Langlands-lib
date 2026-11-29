import Langlands.Representation.Plancherel.UntwistedValueTransport
import Langlands.Representation.Plancherel.ActualConjugateLeviTwist

/-! # Coefficient values along identity carrier maps

When twisting, pulling back and conjugating to an equal subgroup all keep the
carrier of a smooth representation, the induced maps of coefficient tensors
keep every vector and every underlying linear functional. Untwisted values of
two such chains therefore differ by one fixed conjugation of values.
-/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory
open scoped NNReal TensorProduct

namespace Langlands.Plancherel.TranslatedCoefficientValue

open Aubert.General Induction

section Source

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  {M N : Subgroup H} {I J : Type*} (ν : I → (M →* ℝ≥0ˣ)) (ν' : J → (N →* ℝ≥0ˣ))
  (hM : ∀ x : H, x ∈ N ↔ (1 : H)⁻¹ * x * 1 ∈ M)
  (h' : ∀ x : H, x ∈ M ↔ (1 : H)⁻¹ * x * 1 ∈ N)

set_option quotPrecheck false in
local notation "Tw" A:max u:max => (A).twist (u).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker _ (u))

variable (π : SmoothRep.{0, u, uV} ℂ M) (z : unramifiedCharacters ν)
  (u₁ u₂ : unramifiedCharacters ν')

/-- Twisting the identity conjugate of a twist by a further character is the
twist of the identity conjugate by the product character. -/
def conjugateTwistTwistEquiv
    (hu : ∀ x : N, u₁.val x * z.val (conjugationEquiv 1 hM x) = u₂.val x) :
    (Tw ((conjugationFunctor 1 hM).obj (Tw π z)) u₁).representation.Equiv
      (Tw ((conjugationFunctor 1 hM).obj π) u₂).representation :=
  pullbackTwistTwistEquiv (conjugationEquiv 1 hM) π z.val.toMonoidHom u₁.val.toMonoidHom
    u₂.val.toMonoidHom _ _ _ hu

/-- Conjugating back a trivially twisted identity conjugate. -/
def conjugateTwistBackEquiv (A : SmoothRep.{0, u, uV} ℂ M)
    (hu : ∀ x : M, u₁.val (conjugationEquiv 1 h' x) = 1) :
    ((conjugationFunctor 1 h').obj (Tw ((conjugationFunctor 1 hM).obj A) u₁)).representation.Equiv
      A.representation :=
  pullbackTwistPullbackEquiv (conjugationEquiv 1 hM) (conjugationEquiv 1 h') A
    u₁.val.toMonoidHom _ (fun x => Subtype.ext (by simp [conjugationEquiv]))
    hu

/-- The untwisted value of the twist comparison is the identity conjugate of
the untwisted intrinsic value. -/
theorem untwist_conjugateTwistTwistEquiv
    (hu : ∀ x : N, u₁.val x * z.val (conjugationEquiv 1 hM x) = u₂.val x)
    (hb : ∀ x : M, u₁.val (conjugationEquiv 1 h' x) = 1)
    (t : CoefficientTensor (Tw ((conjugationFunctor 1 hM).obj (Tw π z)) u₁)) :
    productCompactTwistTensorEquiv ν' u₂ ((conjugationFunctor 1 hM).obj π)
        (coefficientTensorCongr (conjugateTwistTwistEquiv ν ν' hM π z u₁ u₂ hu) t) =
      conjugateValue 1 hM π (productCompactTwistTensorEquiv ν z π
        (productCoefficientLeviEquiv (conjugateTwistBackEquiv ν' hM h' u₁ (Tw π z) hb)
          (conjugateValue 1 h' _ t))) := by
  have hEq : (productCompactTwistTensorEquiv ν' u₂ ((conjugationFunctor 1 hM).obj π)).toLinearMap.comp
      (coefficientTensorCongr (conjugateTwistTwistEquiv ν ν' hM π z u₁ u₂ hu)).toLinearMap =
      (conjugateValue 1 hM π).toLinearMap.comp ((productCompactTwistTensorEquiv ν z π).toLinearMap.comp
        ((productCoefficientLeviEquiv (conjugateTwistBackEquiv ν' hM h' u₁ (Tw π z) hb)).toLinearMap.comp
          (conjugateValue 1 h' _).toLinearMap)) := by
    apply TensorProduct.ext'
    intro a ℓ
    rfl
  exact DFunLike.congr_fun hEq t

end Source

section Target

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  {M N L Q : Subgroup H} {I J I' : Type*} (ν : I → (M →* ℝ≥0ˣ)) (νL : J → (L →* ℝ≥0ˣ))
  (ν' : I' → (Q →* ℝ≥0ˣ))
  (f : N ≃ₜ* M) (f₁ : L ≃ₜ* N) (h₂ : ∀ x : H, x ∈ Q ↔ (1 : H)⁻¹ * x * 1 ∈ L) (e : Q ≃ₜ* M)
  (hfe : ∀ x, f (f₁ (conjugationEquiv 1 h₂ x)) = e x)
  (π : SmoothRep.{0, u, uV} ℂ M)

set_option quotPrecheck false in
local notation "Tw" A:max u:max => (A).twist (u).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker _ (u))

/-- The target value chain of a twisted representative: insert the shifted
twist on the compact coefficient tensor, transport to the twisted
representative, conjugate the values by the identity, identify the literal
target twist and remove that twist. These maps keep the vectors and the
underlying smooth functionals, so the chain equals the untwisted transport of
the identity conjugate. -/
theorem targetTensorChain_eq (u : unramifiedCharacters ν) (b₁ b₂ : unramifiedCharacters νL)
    (v : unramifiedCharacters ν')
    (hb : ∀ x : L, b₁.val x * u.val (f (f₁ x)) = b₂.val x)
    (hb₁ : ∀ x : Q, b₁.val (conjugationEquiv 1 h₂ x) = 1)
    (hv : ∀ x : Q, v.val x = u.val (e x))
    (t : CoefficientTensor (SmoothRep.pullback f₁ (SmoothRep.pullback f π))) :
    productCompactTwistTensorEquiv ν' v (SmoothRep.pullback e π)
        (productCoefficientLeviEquiv
          (ActualConjugateLeviTwist.pullbackTwistEquiv e π u.val.toMonoidHom v.val.toMonoidHom
            (unramifiedCharacter_isOpen_ker _ u) (unramifiedCharacter_isOpen_ker _ v) hv)
          (productCoefficientLeviEquiv
            (pullbackTwistThreeEquiv f f₁ (conjugationEquiv 1 h₂) e (Tw π u) b₁.val.toMonoidHom
              (unramifiedCharacter_isOpen_ker _ b₁) hfe hb₁)
            (conjugateValue 1 h₂ _
              (productCoefficientLeviEquiv
                (pullbackPullbackTwistTwistEquiv f f₁ π u.val.toMonoidHom b₁.val.toMonoidHom
                  b₂.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ u)
                  (unramifiedCharacter_isOpen_ker _ b₁) (unramifiedCharacter_isOpen_ker _ b₂)
                  hb).symm
                ((productCompactTwistTensorEquiv νL b₂
                  (SmoothRep.pullback f₁ (SmoothRep.pullback f π))).symm t))))) =
      productCoefficientLeviEquiv (pullbackThreeEquiv f f₁ (conjugationEquiv 1 h₂) e π hfe)
        (conjugateValue 1 h₂ _ t) := by
  have hEq : ((productCompactTwistTensorEquiv ν' v (SmoothRep.pullback e π)).toLinearMap.comp
      ((productCoefficientLeviEquiv
          (ActualConjugateLeviTwist.pullbackTwistEquiv e π u.val.toMonoidHom v.val.toMonoidHom
            (unramifiedCharacter_isOpen_ker _ u) (unramifiedCharacter_isOpen_ker _ v)
            hv)).toLinearMap.comp
        ((productCoefficientLeviEquiv
            (pullbackTwistThreeEquiv f f₁ (conjugationEquiv 1 h₂) e (Tw π u) b₁.val.toMonoidHom
              (unramifiedCharacter_isOpen_ker _ b₁) hfe hb₁)).toLinearMap.comp
          ((conjugateValue 1 h₂ _).toLinearMap.comp
            ((productCoefficientLeviEquiv
                (pullbackPullbackTwistTwistEquiv f f₁ π u.val.toMonoidHom b₁.val.toMonoidHom
                  b₂.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ u)
                  (unramifiedCharacter_isOpen_ker _ b₁) (unramifiedCharacter_isOpen_ker _ b₂)
                  hb).symm).toLinearMap.comp
              (productCompactTwistTensorEquiv νL b₂
                (SmoothRep.pullback f₁ (SmoothRep.pullback f π))).symm.toLinearMap))))) =
      (productCoefficientLeviEquiv
          (pullbackThreeEquiv f f₁ (conjugationEquiv 1 h₂) e π hfe)).toLinearMap.comp
        (conjugateValue 1 h₂ _).toLinearMap := by
    apply TensorProduct.ext'
    intro a ℓ
    rfl
  exact DFunLike.congr_fun hEq t

end Target

end Langlands.Plancherel.TranslatedCoefficientValue
