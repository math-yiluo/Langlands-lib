import Langlands.Automorphic.Unramified.CyclicReferenceLift
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.BaseChange.HeckeTwistCompletionEquivalences

/-! # Exact normalization of the inducing component on a cyclic-induction fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Correspondence Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open scoped WithZero NNReal

universe v uW

private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type} [Field L] [NumberField L] {n : ℕ}
    {w : FinitePlace L} (A : LocalRealization L n w) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option backward.isDefEq.respectTransparency false in
/-- Remove a unitary unramified twist from the distinguished component by twisting
the cuspidal presentation by an imaginary power of the idelic norm. -/
def CyclicInductionFibreReferenceNormalizationStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)]
    (r : ℕ) (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} T),
    HasUnitaryCentralCharacter T → HasIrreducibleAdmissibleComponents P →
    ∀ (w : FinitePlace L) (E : Type v) [Field E] (θ : E ≃+* w.adicCompletion L)
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W)
      (η : (w.adicCompletion L)ˣ →* ℂˣ),
    (∀ a : (w.adicCompletion L)ˣ, Valued.v (a : w.adicCompletion L) = 1 → η a = 1) →
    (∀ a, ‖(η a : ℂ)‖ = 1) →
    Nonempty ((twist (η.comp GeneralLinear.determinant)
      (τ.comp (Matrix.GeneralLinearGroup.map θ.symm.toRingHom))).Equiv
      (P.localComponent w).representation) →
    ∃ t : ℝ,
      let ξ := HeckeCharacter.normPower L ((t : ℂ) * Complex.I)
      (ξ.finiteComponent w).toMonoidHom = η⁻¹ ∧
      HasUnitaryCentralCharacter (T.heckeDeterminantTwist ξ) ∧
      HasIrreducibleAdmissibleComponents (P.heckeDeterminantTwist ξ) ∧
      Nonempty ((presentationComponentVia (P.heckeDeterminantTwist ξ) w θ).Equiv τ)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An inverse local unitary unramified character is supplied by a global norm power. -/
theorem cyclicInductionFibreReferenceNormalization :
    CyclicInductionFibreReferenceNormalizationStatement.{v, uW} := by
  intro L _ _ _ r T P hT hP w E _ θ W _ _ τ η hη hunit ⟨e⟩
  let D := (padicField w).canonicalTopologicalData
  have hηinv : D.IsUnramifiedCharacter η⁻¹ := by
    intro a ha
    have habs : D.normalizedAbs (a : w.adicCompletion L) = 1 := by
      have h := MonoidHom.mem_ker.mp ha
      exact congrArg (fun z : ℝ≥0ˣ => (z.val : ℝ)) h
    rw [RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm] at habs
    have hva := (Valued.toNormedField.norm_eq_one_iff (Γ₀ := ℤᵐ⁰)).mp habs
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, hη a hva, inv_one]
  obtain ⟨t, ht⟩ := Automorphic.Unramified.exists_normPower_finiteComponent_eq w η⁻¹ hηinv
    (fun a => by rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hunit a, inv_one])
  let ξ := HeckeCharacter.normPower L ((t : ℂ) * Complex.I)
  let δ := (η.comp (GeneralLinear.determinant (n := r + 1)))⁻¹
  have hδ : determinantQuasiCharacter (padicField w) r.succPNat
      (quasicharacterBase w (ξ.finiteComponent w)) = δ := by
    ext g : 1
    exact DFunLike.congr_fun ht (GeneralLinear.determinant g)
  have eξ := heckeTwistAtCompletionEquiv P w ξ
  dsimp only at eξ
  rw [hδ] at eξ
  have eloc := (twistEquiv δ e).trans eξ
  dsimp only [δ] at eloc
  rw [twist_inv_twist] at eloc
  refine ⟨t, ht, TraceFormula.hasUnitaryCentralCharacter_heckeDeterminantTwist (r := r) hT ξ
    (NormPowerTwist.norm_normPower_ofReal_mul_I t),
    P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents ξ hP, ⟨?_⟩⟩
  refine Representation.Equiv.mk eloc.symm.toLinearEquiv fun g => ?_
  let g' := Matrix.GeneralLinearGroup.map θ.toRingHom g
  have hg : Matrix.GeneralLinearGroup.map θ.symm.toRingHom g' = g := by
    apply Units.ext
    ext i j
    exact θ.symm_apply_apply (g i j)
  have h := eloc.symm.toIntertwiningMap.isIntertwining' g'
  change _ = τ (Matrix.GeneralLinearGroup.map θ.symm.toRingHom g') ∘ₗ _ at h
  rw [hg] at h
  exact h

end Langlands.BaseChange
