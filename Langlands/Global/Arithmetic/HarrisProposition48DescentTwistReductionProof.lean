import Langlands.Global.Arithmetic.HarrisProposition48DescentTwistReductionStatement
import Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof
import Langlands.Global.Arithmetic.HarrisCMNormKernelRealFactorProof
import Langlands.Global.Arithmetic.HarrisCMFiniteRealCharacterExtensionProof
import Langlands.Global.Arithmetic.HarrisWeakBaseChangeConjugateDualDescentProof
import Langlands.Automorphic.CuspidalContragredientExistenceProof
import Langlands.Automorphic.RegularHighestWeight

/-!
# The twist of a descent to the hypotheses of Theorem 1.2, from cyclic stable descent

Proof of `Proposition48DescentTheorem12TwistReductionStatement`, following Harris (1998),
proof of Lemma 1.6. The conjugate contragredient of a weak descent `S₀` is a weak descent of
the same conjugate self-dual class, so by the totally complex cyclic stable descent it is the
twist of `S₀` by a character `χ` trivial on norms. That character is `α · αᶜ` for a
finite-order `α`, and `S₀ ⊗ (α ∘ det)` is conjugate self-dual, keeps the regular highest
weight of `S₀` and is supercuspidal where `S₀` is.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Automorphic

open Langlands.Global

section RegularHighestWeight

variable {F : Type*} [Field F] [NumberField F]

local instance twistReductionRationalGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance twistReductionContinuousGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance twistReductionSmoothGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance twistReductionFormsGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance twistReductionStableGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance twistReductionSpaceGroup {n : ℕ} (S : OperatorRealization F n) :
    AddCommGroup S.Space := Submodule.addCommGroup _

/-- A finite-order determinant twist keeps the infinitesimal character, and hence a
regular highest weight at infinity. -/
theorem OperatorRealization.determinantTwist_hasRegularHighestWeight {n : ℕ}
    {S : OperatorRealization F n} (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (hS : S.HasRegularHighestWeight) : (S.determinantTwist χ hχ).HasRegularHighestWeight := by
  obtain ⟨c, hc, hSc⟩ := hS
  refine ⟨c, hc, fun z f => ?_⟩
  obtain ⟨g, rfl⟩ := (S.determinantTwistEquiv χ hχ).surjective f
  exact (S.determinantTwistEquiv_differential χ hχ _ g).trans
    ((congrArg (S.determinantTwistEquiv χ hχ) (hSc z g)).trans
      ((S.determinantTwistEquiv χ hχ).map_smul _ _))

end RegularHighestWeight

end Langlands.Automorphic

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified

/-- **Harris 1998, proof of Lemma 1.6, for the descent step of Proposition 4.8.** The
totally complex cyclic stable descent (Arthur–Clozel, Lemma III.6.3) implies that a weak
descent of a stable, conjugate self-dual Mackey constituent, all of whose descents have
regular highest weight and a supercuspidal component at the auxiliary place, has a
finite-order determinant twist that is conjugate self-dual, of regular highest weight and
supercuspidal at the auxiliary place. -/
theorem proposition48DescentTheorem12TwistReduction :
    Proposition48DescentTheorem12TwistReductionStatement.{uF, uV} := by
  intro hDesc Q D _hvalid _hspaced hprime _hsingle
  let _ : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  intro _ r S _hr hunit hcsd _hmack hstable hprops _φ _hφ S₀ hS₀
  have : IsGalois Q.E D := hprime.1
  have : IsCyclic (D ≃ₐ[Q.E] D) := hprime.2.1
  -- The fibre of descents of `S` (Arthur–Clozel, Lemma III.6.3).
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{0, 0} Q.E D).1
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := D ≃ₐ[Q.E] D)
  obtain ⟨c, -, -, hfib, -⟩ := hDesc Q.E D σ hσ η hη r S hunit (hstable σ)
  -- The conjugate contragredient of `S₀` is again a descent of `S`.
  obtain ⟨Sdual, hdual⟩ := cuspidalContragredientExistence.{0} Q.E r S₀
  have hSdual := weakBaseChangeConjugateDualDescent.{0, 0, uV, uV} Q.E D r S₀ Sdual S hdual
    hcsd hS₀
  -- Both are twists of `c` by powers of `η`, so they differ by a twist trivial on norms.
  obtain ⟨i, -, hi⟩ := (hfib S₀.isoClass).mp hS₀
  obtain ⟨j, -, hj⟩ := (hfib Sdual.complexConj.isoClass).mp hSdual
  have htw := hi.symm.trans hj
  have hnorm : ((η ^ i)⁻¹ * η ^ j).IsTrivialOnNorm D := by
    intro x
    set y := AdelicFunctoriality.ideleClassNorm (K := Q.E) (L := D) x
    have hx : η y = 1 := hη.isTrivialOnNorm x
    have hinv : ((η ^ i)⁻¹ : HeckeCharacter Q.E) y = ((η ^ i) y)⁻¹ := rfl
    rw [ContinuousMonoidHom.mul_apply, hinv, ContinuousMonoidHom.pow_apply,
      ContinuousMonoidHom.pow_apply, hx, one_pow, one_pow, inv_one, one_mul]
  -- The correcting character `α` with `α · αᶜ = χ`.
  obtain ⟨η₀, hfin, hinf, hη₀⟩ := cmNormKernelRealFactor.{0, 0} Q.E D _ hnorm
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
