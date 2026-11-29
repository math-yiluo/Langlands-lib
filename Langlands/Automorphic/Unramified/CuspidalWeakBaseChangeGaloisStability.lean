import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof

/-! # Galois stability of a cuspidal weak base change from Euler rigidity -/

noncomputable section

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Automorphic.CuspidalOperatorRealization

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {r : ℕ}

/-- At fixed positive rank, upper Euler constituent recovery identifies two
cuspidal weak base changes of a single lower class. -/
theorem cuspidalWeakBaseChange_eq_of_eulerConstituentRecovery
    (hRigid : CuspidalEulerConstituentRecoveryStatement.{uE, uW})
    {c : IsoClass F r} {d d' : IsoClass E r}
    (h : IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} d c)
    (h' : IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} d' c) : d = d' := by
  have hdata :=
    IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery hRigid
      ((IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff d c).mpr h)
      ((IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff d' c).mpr h')
  apply PositiveRankCuspidalClass.ofFixedRank_injective r
  exact Multiset.singleton_inj.mp hdata

/-- Upper Euler constituent recovery implies Galois stability of an actual
cuspidal weak base change. -/
def CuspidalWeakBaseChangeGaloisStabilityStatement : Prop :=
  CuspidalEulerConstituentRecoveryStatement.{uE, uW} →
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (c : IsoClass F r) (d : IsoClass E r),
    IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} d c →
    ∀ σ : E ≃ₐ[F] E, d.IsGaloisStable σ

theorem cuspidalWeakBaseChangeGaloisStability :
    CuspidalWeakBaseChangeGaloisStabilityStatement.{uF, uE, uV, uW} := by
  intro hRigid F E _ _ _ _ _ _ _ r c d hbc σ
  let DF := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank c)
  let DE := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d)
  have hdata : IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW} DE DF :=
    (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff d c).mpr hbc
  have hconj := isobaricWeakBaseChangeEquivariance F E (RingEquiv.refl F) σ.toRingEquiv
    (fun x => σ.commutes x) DF DE hdata
  change IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}
    (DE.arithmeticComap σ.toRingEquiv.symm) (DF.arithmeticComap (RingEquiv.refl F)) at hconj
  simp only [DE, DF, IsobaricData.arithmeticComap_ofCuspidal,
    PositiveRankCuspidalClass.arithmeticComap_ofFixedRank,
    IsoClass.arithmeticComap_refl] at hconj
  apply (IsoClass.isGaloisStable_iff σ d).mpr
  exact cuspidalWeakBaseChange_eq_of_eulerConstituentRecovery hRigid
    ((IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff (IsoClass.galoisConj σ d) c).mp hconj) hbc

end Langlands.Automorphic.Unramified
