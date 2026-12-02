import Langlands.Global.Arithmetic.HarrisProposition48DescentTwistReductionProof
import Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof

/-!
# The twist of a descent to the hypotheses of Theorem 1.2

Proof of `Proposition48DescentTheorem12TwistStatement`, following Harris (1998), proof of
Lemma 1.6, with no cyclic descent premise. The conjugate contragredient of a weak descent
`S₀` is a weak descent of the same conjugate self-dual class. Two weak descents of one class
have the same residue-degree powers, so by the cyclic cuspidal fibre theorem
(Arthur–Clozel, Theorem III.3.1) they differ by the twist by a character `χ` trivial on
norms. That character is `α · αᶜ` for a finite-order `α`, and `S₀ ⊗ (α ∘ det)` is conjugate
self-dual, keeps the regular highest weight of `S₀` and is supercuspidal where `S₀` is.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified

/-- **Harris 1998, proof of Lemma 1.6, for the descent step of Proposition 4.8.** A weak
descent of a stable, conjugate self-dual Mackey constituent, all of whose descents have
regular highest weight and a supercuspidal component at the auxiliary place, has a
finite-order determinant twist that is conjugate self-dual, of regular highest weight and
supercuspidal at the auxiliary place. -/
theorem proposition48DescentTheorem12Twist :
    Proposition48DescentTheorem12TwistStatement.{uF, uV} := by
  intro Q D _hvalid _hspaced hprime _hsingle
  let _ : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  intro _ r S _hr _hunit hcsd _hmack _hstable hprops _φ _hφ S₀ hS₀
  have : IsGalois Q.E D := hprime.1
  have : IsCyclic (D ≃ₐ[Q.E] D) := hprime.2.1
  -- The conjugate contragredient of `S₀` is again a descent of `S`.
  obtain ⟨Sdual, hdual⟩ := cuspidalContragredientExistence.{0} Q.E r S₀
  have hSdual := weakBaseChangeConjugateDualDescent.{0, 0, uV, uV} Q.E D r S₀ Sdual S hdual
    hcsd hS₀
  -- Two descents of one class differ by a twist trivial on norms (Arthur–Clozel, III.3.1).
  obtain ⟨s, s', hs, hs', hsame⟩ :=
    CyclicStableDescentReduction.exists_sameResidueDegreePowers hS₀ hSdual
  obtain ⟨χ, hnorm, htw⟩ := cyclicCuspidalFiber.{0, 0, uV, uV} Q.E D r _ _ s s' hs hs' hsame
  -- The correcting character `α` with `α · αᶜ = χ`.
  obtain ⟨η₀, hfin, hinf, hη₀⟩ := cmNormKernelRealFactor.{0, 0} Q.E D χ hnorm
  obtain ⟨α, hα, -, hαα⟩ := cmFiniteRealCharacterExtension.{0} Q.E η₀ hfin hinf
  rw [hη₀, ← hαα] at htw
  -- The twist `T₀ = S₀ ⊗ (α ∘ det)`.
  obtain ⟨hreg, hsc⟩ := hprops S₀.isoClass hS₀
  refine ⟨α, S₀.determinantTwist α hα, hα,
    OperatorRealization.isDeterminantMultiple_determinantTwist S₀.realization α hα, ?_, ?_, ?_⟩
  · rw [CuspidalOperatorRealization.isoClass_isConjugateSelfDual_iff]
    exact OperatorRealization.determinantTwist_isConjugateSelfDual α hα hdual htw
  · rw [CuspidalOperatorRealization.isoClass_hasRegularHighestWeight_iff] at hreg ⊢
    exact OperatorRealization.determinantTwist_hasRegularHighestWeight α hα hreg
  · obtain ⟨P, hP⟩ :=
      (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff S₀ Q.Ps.v).mp hsc
    exact (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff _ Q.Ps.v).mpr
      ⟨P.determinantTwist α hα, P.determinantTwist_localComponent_isSupercuspidal α hα Q.Ps.v hP⟩

end Langlands.Global.Harris
