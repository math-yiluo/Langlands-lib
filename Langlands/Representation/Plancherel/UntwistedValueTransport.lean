import Langlands.Representation.Plancherel.TranslatedCoefficientInverse

/-! # Untwisted coefficient values along identity vector maps

Removal of an unramified twist identifies the coefficient tensors of a twist
with those of the untwisted object. Inducing equivalences between twists that
act on vectors by a fixed map therefore act on untwisted coefficient values by
one fixed map, whatever the twisting characters are. This also holds after an
intermediate coefficient-value conjugation into another subgroup. Finally, a
vector of a compact induction picture is determined by its values.
-/

noncomputable section

set_option maxRecDepth 4096

universe u uV uW uX

open CategoryTheory
open scoped NNReal TensorProduct

namespace Langlands.Plancherel.TranslatedCoefficientValue

open Aubert.General Induction

section Untwist

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  {M N : Subgroup H} {I J : Type*} (ν : I → (M →* ℝ≥0ˣ)) (ν' : J → (N →* ℝ≥0ˣ))

set_option quotPrecheck false in
local notation "Tw" A:max u:max => (A).twist (u).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker _ (u))

/-- Two inducing equivalences between twists of the same two objects, with the
same vector map, act in the same way on untwisted coefficient values. -/
theorem untwist_congr_untwist_symm_eq (A : SmoothRep.{0, u, uV} ℂ M)
    (B : SmoothRep.{0, u, uW} ℂ M) (u₁ u₂ w₁ w₂ : unramifiedCharacters ν)
    (e₁ : (Tw A u₁).representation.Equiv (Tw B w₁).representation)
    (e₂ : (Tw A u₂).representation.Equiv (Tw B w₂).representation)
    (he : ∀ v : A, e₁ v = e₂ v) (t : CoefficientTensor A) :
    productCompactTwistTensorEquiv ν w₁ B
        (coefficientTensorCongr e₁ ((productCompactTwistTensorEquiv ν u₁ A).symm t)) =
      productCompactTwistTensorEquiv ν w₂ B
        (coefficientTensorCongr e₂ ((productCompactTwistTensorEquiv ν u₂ A).symm t)) := by
  have hs : ∀ b : B, e₁.symm b = e₂.symm b := by
    intro b
    apply e₁.injective
    exact (e₁.apply_symm_apply b).trans
      ((e₂.apply_symm_apply b).symm.trans (he (e₂.symm b)).symm)
  have hEq : (productCompactTwistTensorEquiv ν w₁ B).toLinearMap.comp
      ((coefficientTensorCongr e₁).toLinearMap.comp
        (productCompactTwistTensorEquiv ν u₁ A).symm.toLinearMap) =
      (productCompactTwistTensorEquiv ν w₂ B).toLinearMap.comp
        ((coefficientTensorCongr e₂).toLinearMap.comp
          (productCompactTwistTensorEquiv ν u₂ A).symm.toLinearMap) := by
    apply TensorProduct.ext'
    intro a ℓ
    change e₁ a ⊗ₜ[ℂ] _ = e₂ a ⊗ₜ[ℂ] _
    rw [he a]
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    change ℓ.val (e₁.symm b) = ℓ.val (e₂.symm b)
    exact congrArg ℓ.val (hs b)
  exact DFunLike.congr_fun hEq t

/-- The untwisted value of a transported coefficient tensor is computed by the
second inducing equivalence on the untwisted value of the tensor. -/
theorem untwist_congr_eq_untwist_symm (A : SmoothRep.{0, u, uV} ℂ M)
    (B : SmoothRep.{0, u, uW} ℂ M) (u₁ u₂ w₁ w₂ : unramifiedCharacters ν)
    (e₁ : (Tw A u₁).representation.Equiv (Tw B w₁).representation)
    (e₂ : (Tw A u₂).representation.Equiv (Tw B w₂).representation)
    (he : ∀ v : A, e₁ v = e₂ v) (v : CoefficientTensor (Tw A u₁)) :
    productCompactTwistTensorEquiv ν w₁ B (coefficientTensorCongr e₁ v) =
      productCompactTwistTensorEquiv ν w₂ B
        (coefficientTensorCongr e₂ ((productCompactTwistTensorEquiv ν u₂ A).symm
          (productCompactTwistTensorEquiv ν u₁ A v))) := by
  have h := untwist_congr_untwist_symm_eq ν A B u₁ u₂ w₁ w₂ e₁ e₂ he
    (productCompactTwistTensorEquiv ν u₁ A v)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

variable (g : H) (hM : ∀ x : H, x ∈ N ↔ g⁻¹ * x * g ∈ M)

/-- After an intermediate inducing equivalence into a twist and an
equivalence out of the conjugate, which together act on vectors as a fixed
equivalence `ι`, the conjugated untwisted values are transported along `ι`. -/
theorem untwist_conjugateValue_congr_of_eq (A : SmoothRep.{0, u, uV} ℂ M)
    (X : SmoothRep.{0, u, uX} ℂ M) (B : SmoothRep.{0, u, uW} ℂ N)
    (z : unramifiedCharacters ν) (w : unramifiedCharacters ν')
    (ι : ((conjugationFunctor g hM).obj A).representation.Equiv B.representation)
    (S : X.representation.Equiv (Tw A z).representation)
    (e : ((conjugationFunctor g hM).obj X).representation.Equiv (Tw B w).representation)
    (he : ∀ v : A, e (S.symm v) = ι v) (t : CoefficientTensor (Tw A z)) :
    productCompactTwistTensorEquiv ν' w B
        (productCoefficientLeviEquiv e
          (conjugateValue g hM X (productCoefficientLeviEquiv S.symm t))) =
      productCoefficientLeviEquiv ι
        (conjugateValue g hM A (productCompactTwistTensorEquiv ν z A t)) := by
  have hs : ∀ b : B, S (e.symm b) = ι.symm b := by
    intro b
    have h1 : e (S.symm (ι.symm b)) = b := (he (ι.symm b)).trans (ι.apply_symm_apply b)
    have h2 : e.symm b = S.symm (ι.symm b) :=
      ((e.symm_apply_apply _).symm.trans (congrArg e.symm h1)).symm
    exact (congrArg S h2).trans (S.apply_symm_apply _)
  have hEq : (productCompactTwistTensorEquiv ν' w B).toLinearMap.comp
      ((productCoefficientLeviEquiv e).toLinearMap.comp ((conjugateValue g hM X).toLinearMap.comp
        (productCoefficientLeviEquiv S.symm).toLinearMap)) =
      (productCoefficientLeviEquiv ι).toLinearMap.comp
        ((conjugateValue g hM A).toLinearMap.comp
          (productCompactTwistTensorEquiv ν z A).toLinearMap) := by
    apply TensorProduct.ext'
    intro a ℓ
    change e (S.symm a) ⊗ₜ[ℂ] _ = ι a ⊗ₜ[ℂ] _
    rw [he a]
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    change ℓ.val (S (e.symm b)) = ℓ.val (ι.symm b)
    exact congrArg ℓ.val (hs b)
  exact DFunLike.congr_fun hEq t

/-- The same transport of conjugated untwisted values, with the inducing
equivalence into the twist applied to the value rather than inverted. -/
theorem untwist_conjugateValue_congr (A : SmoothRep.{0, u, uV} ℂ M)
    (X : SmoothRep.{0, u, uX} ℂ M) (B : SmoothRep.{0, u, uW} ℂ N)
    (z : unramifiedCharacters ν) (w : unramifiedCharacters ν')
    (ι : ((conjugationFunctor g hM).obj A).representation.Equiv B.representation)
    (S : X.representation.Equiv (Tw A z).representation)
    (e : ((conjugationFunctor g hM).obj X).representation.Equiv (Tw B w).representation)
    (he : ∀ v : X, e v = ι (S v)) (t : CoefficientTensor X) :
    productCompactTwistTensorEquiv ν' w B
        (productCoefficientLeviEquiv e (conjugateValue g hM X t)) =
      productCoefficientLeviEquiv ι
        (conjugateValue g hM A (productCompactTwistTensorEquiv ν z A
          (productCoefficientLeviEquiv S t))) := by
  have hs : ∀ b : B, e.symm b = S.symm (ι.symm b) := by
    intro b
    have h1 : e (S.symm (ι.symm b)) = b :=
      (he _).trans ((congrArg ι (S.apply_symm_apply _)).trans (ι.apply_symm_apply b))
    exact (congrArg e.symm h1).symm.trans (e.symm_apply_apply _)
  have hEq : (productCompactTwistTensorEquiv ν' w B).toLinearMap.comp
      ((productCoefficientLeviEquiv e).toLinearMap.comp (conjugateValue g hM X).toLinearMap) =
      (productCoefficientLeviEquiv ι).toLinearMap.comp
        ((conjugateValue g hM A).toLinearMap.comp
          ((productCompactTwistTensorEquiv ν z A).toLinearMap.comp
            (productCoefficientLeviEquiv S).toLinearMap)) := by
    apply TensorProduct.ext'
    intro a ℓ
    change e a ⊗ₜ[ℂ] _ = ι (S a) ⊗ₜ[ℂ] _
    rw [he a]
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    change ℓ.val (e.symm b) = ℓ.val (S.symm (ι.symm b))
    exact congrArg ℓ.val (hs b)
  exact DFunLike.congr_fun hEq t

end Untwist

section SameCarrier

variable {M N L Q : Type u} [Group M] [Group N] [Group L] [Group Q]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L] [TopologicalSpace Q]

/-- A twist of the pullback of a twist is the pullback twisted by the product
character, by the identity map of the carrier. -/
def pullbackTwistTwistEquiv (f : N ≃ₜ* M) (A : SmoothRep.{0, u, uV} ℂ M)
    (α : M →* ℂˣ) (β γ : N →* ℂˣ) (hα : IsOpen (α.ker : Set M))
    (hβ : IsOpen (β.ker : Set N)) (hγ : IsOpen (γ.ker : Set N))
    (h : ∀ m, β m * α (f m) = γ m) :
    ((SmoothRep.pullback f (A.twist α hα)).twist β hβ).representation.Equiv
      ((SmoothRep.pullback f A).twist γ hγ).representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' m := by
    ext v
    change (β m : ℂ) • (α (f m) : ℂ) • A.representation (f m) v =
      (γ m : ℂ) • A.representation (f m) v
    rw [← h, smul_smul, Units.val_mul]

/-- The same comparison after a further pullback. -/
def pullbackPullbackTwistTwistEquiv (f : L ≃ₜ* M) (f₁ : N ≃ₜ* L)
    (A : SmoothRep.{0, u, uV} ℂ M)
    (α : M →* ℂˣ) (β γ : N →* ℂˣ) (hα : IsOpen (α.ker : Set M))
    (hβ : IsOpen (β.ker : Set N)) (hγ : IsOpen (γ.ker : Set N))
    (h : ∀ m, β m * α (f (f₁ m)) = γ m) :
    ((SmoothRep.pullback f₁ (SmoothRep.pullback f (A.twist α hα))).twist β hβ).representation.Equiv
      ((SmoothRep.pullback f₁ (SmoothRep.pullback f A)).twist γ hγ).representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' m := by
    ext v
    change (β m : ℂ) • (α (f (f₁ m)) : ℂ) • A.representation (f (f₁ m)) v =
      (γ m : ℂ) • A.representation (f (f₁ m)) v
    rw [← h, smul_smul, Units.val_mul]

/-- Two successive pullbacks along mutually inverse maps, by the identity map
of the carrier. -/
def pullbackPullbackEquiv (f : N ≃ₜ* M) (f₂ : M ≃ₜ* N) (A : SmoothRep.{0, u, uV} ℂ M)
    (h : ∀ x, f (f₂ x) = x) :
    (SmoothRep.pullback f₂ (SmoothRep.pullback f A)).representation.Equiv A.representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' x := by
    ext v
    change A.representation (f (f₂ x)) v = A.representation x v
    rw [h]

/-- A pullback of a trivially twisted pullback along mutually inverse maps, by
the identity map of the carrier. -/
def pullbackTwistPullbackEquiv (f : N ≃ₜ* M) (f₂ : M ≃ₜ* N) (A : SmoothRep.{0, u, uV} ℂ M)
    (β : N →* ℂˣ) (hβ : IsOpen (β.ker : Set N)) (hf : ∀ x, f (f₂ x) = x)
    (hb : ∀ x, β (f₂ x) = 1) :
    (SmoothRep.pullback f₂ ((SmoothRep.pullback f A).twist β hβ)).representation.Equiv
      A.representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' x := by
    ext v
    change (β (f₂ x) : ℂ) • A.representation (f (f₂ x)) v = A.representation x v
    rw [hb, hf, Units.val_one, one_smul]

/-- Three successive pullbacks with the composite of a fourth map, by the
identity map of the carrier. -/
def pullbackThreeEquiv (f : L ≃ₜ* M) (f₁ : N ≃ₜ* L) (f₃ : Q ≃ₜ* N) (fP : Q ≃ₜ* M)
    (A : SmoothRep.{0, u, uV} ℂ M) (h : ∀ x, f (f₁ (f₃ x)) = fP x) :
    (SmoothRep.pullback f₃ (SmoothRep.pullback f₁ (SmoothRep.pullback f A))).representation.Equiv
      (SmoothRep.pullback fP A).representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' x := by
    ext v
    change A.representation (f (f₁ (f₃ x))) v = A.representation (fP x) v
    rw [h]

/-- A pullback of a trivially twisted double pullback, by the identity map of
the carrier. -/
def pullbackTwistThreeEquiv (f : L ≃ₜ* M) (f₁ : N ≃ₜ* L) (f₃ : Q ≃ₜ* N) (fP : Q ≃ₜ* M)
    (A : SmoothRep.{0, u, uV} ℂ M) (β : N →* ℂˣ) (hβ : IsOpen (β.ker : Set N))
    (h : ∀ x, f (f₁ (f₃ x)) = fP x) (hb : ∀ x, β (f₃ x) = 1) :
    (SmoothRep.pullback f₃
        ((SmoothRep.pullback f₁ (SmoothRep.pullback f A)).twist β hβ)).representation.Equiv
      (SmoothRep.pullback fP A).representation where
  toLinearEquiv := LinearEquiv.refl ℂ A
  isIntertwining' x := by
    ext v
    change (β (f₃ x) : ℂ) • A.representation (f (f₁ (f₃ x))) v = A.representation (fP x) v
    rw [hb, h, Units.val_one, one_smul]

end SameCarrier

section Transport

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  {A : SmoothRep.{0, u, uV} ℂ M} {B : SmoothRep.{0, u, uW} ℂ M}

/-- Into an irreducible admissible representation, the product transport does
not depend on the inducing equivalence. -/
theorem productInducedCoefficientTransport_eq_of_target (hB : B.IsAdmissible)
    (hi : B.representation.IsIrreducible) (a b : A.representation.Equiv B.representation)
    (F : productInducedCoefficientObject h hU A) :
    productInducedCoefficientTransport h hU a F = productInducedCoefficientTransport h hU b F := by
  have hb : b = a.trans (a.symm.trans b) := by
    apply Representation.Equiv.ext
    funext v
    exact (congrArg b (a.symm_apply_apply v)).symm
  rw [hb, productInducedCoefficientTransport_trans,
    productInducedCoefficientTransport_independent h hU hB hi (a.symm.trans b)
      (Representation.Equiv.refl _), productInducedCoefficientTransport_refl]

end Transport

section Picture

variable {G : Type u} [Group G] [TopologicalSpace G] {P : Subgroup G} {V : Type uV}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V)

/-- A smooth induced function is determined by its values. -/
theorem smoothFunctions_ext {f f' : SmoothFunctions P σ}
    (h : ∀ x : G, Induction.eval P σ f x = Induction.eval P σ f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

end Picture

end Langlands.Plancherel.TranslatedCoefficientValue
