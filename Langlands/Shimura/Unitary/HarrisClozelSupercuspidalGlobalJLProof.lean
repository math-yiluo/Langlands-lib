import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionProof
import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationProof
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Global Jacquet–Langlands for a central division algebra

`divisionAlgebraSupercuspidalGlobalTransfer` is the global transfer to a central division
algebra over a number field that is division at two finite places, for a cuspidal
realization that is supercuspidal at one of them. `harrisClozelSupercuspidalGlobalJL` proves
`HarrisClozelSupercuspidalGlobalJLStatement`. Both fill the three remaining hypotheses of the
theorems in `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionProof` with
published proofs. See the paired Markdown. -/

noncomputable section

namespace Langlands.Shimura.HarrisClozel

open Langlands.Automorphic Langlands.Automorphic.DivisionHeckeClass
open Langlands.Global Langlands.JacquetLanglands Langlands.TraceFormula

section

open NumberField MeasureTheory
open scoped TensorProduct
open Langlands.Automorphic.GeneralLinearLocalChart Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary OperatorDeterminantSlice

attribute [local instance] globalTransferGLAffine globalTransferGLSmooth
  globalTransferRationalInvariantAddCommGroup globalTransferContinuousRationalAddCommGroup
  globalTransferFiniteSmoothAddCommGroup globalTransferAutomorphicFormsAddCommGroup
  globalTransferStableAddCommGroup globalTransferRealizationAddCommGroup
  globalTransferLocalRealizationAddCommGroup globalTransferLocalGLMeasurable
  globalTransferLocalGLBorel

set_option maxHeartbeats 4000000 in
/-- The global transfer to a central division algebra over a number field: a division algebra
at the finite places `v ≠ w`, split at every other place, and a cuspidal realization trivial on
the split centre with irreducible local components, square-integrable at `v` and `w` and
supercuspidal at `v`, has a global transfer (Clozel 1991, Théorème 3.3(i)). -/
theorem divisionAlgebraSupercuspidalGlobalTransfer
    {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A] [Algebra.IsCentral E A]
    {r : ℕ} (hdim : Module.finrank E A = (r + 1) ^ 2)
    (hdivision : ∀ a : A, a ≠ 0 → IsUnit a)
    {v w : Langlands.Global.FinitePlace E} (hne : v ≠ w)
    (hv : IsDivisionAt E A v) (hw : IsDivisionAt E A w)
    (hsplit : ∀ p : Langlands.Global.FinitePlace E, p ≠ v → p ≠ w → IsSplitAt E A p (r + 1))
    (hsInf : Nonempty (InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E)))
    {S : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{0, 0} S)
    (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hDG : IsConnectedReductive (divisionGroup (E := E) (A := A)))
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hP : ∀ p : Langlands.Global.FinitePlace E, (P.localComponent p).IsIrreducible)
    (hsq₁ : (P.localComponent v).IsSquareIntegrable)
    (hsq₂ : (P.localComponent w).IsSquareIntegrable)
    (hsc₁ : (P.localComponent v).IsSupercuspidal) :
    HasGlobalTransfer P hCST hDG v w χ hχ hSχ b hb :=
  divisionAlgebraSupercuspidalGlobalTransfer_of_remaining
    groupSchemeL2RestrictedTraceFactorization divisionAlgebraHeckeClassFiniteness
    jacquetLanglandsCharZero.{0, 0, 0}
    hdim hdivision hne hv hw hsplit hsInf P χ hχ hSχ b hb hCST hDG hS hP hsq₁ hsq₂ hsc₁

end

/-- Global Jacquet–Langlands existence for the Harris division algebra, for cuspidal
representations supercuspidal at the two division places (Clozel 1991, Théorème 3.3(i)). -/
theorem harrisClozelSupercuspidalGlobalJL : HarrisClozelSupercuspidalGlobalJLStatement :=
  harrisClozelSupercuspidalGlobalJLReduction groupSchemeL2RestrictedTraceFactorization
    divisionAlgebraHeckeClassFiniteness jacquetLanglandsCharZero.{0, 0, 0}

end Langlands.Shimura.HarrisClozel
