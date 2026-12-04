import Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement
import Langlands.Automorphic.Unramified.CuspidalDeterminantTwistArithmeticComapProof
import Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeNormTwistProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.ClassFieldTheory.Local.FiniteArtinTransport
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.AdelicFunctoriality.IdeleClassNormTransport
import Mathlib.Algebra.Field.Shrink

/-! # The norm-kernel twists in a unitary cuspidal descent fibre -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open CyclicStableDescentReduction

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

set_option maxHeartbeats 1500000 in
/-- Transport exclusion of a norm-trivial self-twist from the small models of
the number fields to the supplied weak cuspidal descent. -/
theorem eq_one_of_weakBaseChangeSelfTwist
    (hPair : CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement.{uV, uW})
    {r : ℕ} {S : CuspidalOperatorRealization F r} {T : CuspidalOperatorRealization E r}
    (hS : HasUnitaryCentralCharacter S) (hT : HasUnitaryCentralCharacter T)
    (hBC : IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass)
    {χ : HeckeCharacter F} (hχ : χ.IsTrivialOnNorm E)
    (hSelf : IsoClass.IsFiniteOrderDeterminantTwist χ S.isoClass S.isoClass) :
    χ = 1 := by
  let : Small.{0} F := small_of_injective (Module.finBasis ℚ F).equivFun.injective
  let : Small.{0} E := small_of_injective (Module.finBasis ℚ E).equivFun.injective
  let F₀ := Shrink.{0} F
  let E₀ := Shrink.{0} E
  let e : F₀ ≃+* F := Shrink.ringEquiv F
  let f : E₀ ≃+* E := Shrink.ringEquiv E
  have : NumberField F₀ := NumberField.of_ringEquiv _ _ e.symm
  have : NumberField E₀ := NumberField.of_ringEquiv _ _ f.symm
  have : CompactSpace (AdeleQuotient F₀) := adeleQuotientCompact F₀
  have : CompactSpace (AdeleQuotient E₀) := adeleQuotientCompact E₀
  let : Algebra F₀ E₀ :=
    (f.symm.toRingHom.comp ((algebraMap F E).comp e.toRingHom)).toAlgebra
  have hcomm (x : F₀) : f (algebraMap F₀ E₀ x) = algebraMap F E (e x) :=
    f.apply_symm_apply _
  have hcomm' (x : F) : f.symm (algebraMap F E x) = algebraMap F₀ E₀ (e.symm x) := by
    apply f.injective
    rw [f.apply_symm_apply, hcomm, e.apply_symm_apply]
  have : IsGalois F₀ E₀ := IsGalois.of_equiv_equiv (f := e.symm) (g := f.symm)
    (RingHom.ext fun x => (hcomm' x).symm)
  let gal := Langlands.LocalClassField.FiniteArtinTransport.galoisEquiv e f
    (RingHom.ext fun x => (hcomm x).symm)
  have : IsCyclic (E₀ ≃ₐ[F₀] E₀) := gal.isCyclic.mpr inferInstance
  let S₀ := S.arithmeticComap e
  let T₀ := T.arithmeticComap f
  have hS₀ : HasUnitaryCentralCharacter S₀ :=
    arithmeticComapUnitaryCentralCharacter F₀ F e r S hS
  have hT₀ : HasUnitaryCentralCharacter T₀ :=
    arithmeticComapUnitaryCentralCharacter E₀ E f r T hT
  obtain ⟨s, t, hs, ht, hst⟩ := hBC
  have hst₀ := hst.reindex_of_comm e.symm f.symm hcomm'
  rw [← finitePlaceEquiv_symm, ← finitePlaceEquiv_symm, RingEquiv.symm_symm,
    RingEquiv.symm_symm] at hst₀
  have hBC₀ : IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uW} T₀.isoClass S₀.isoClass :=
    ⟨_, _, cuspidalSpectralArithmeticComap.{0, uF, uV} F₀ F e r S.isoClass s hs,
      cuspidalSpectralArithmeticComap.{0, uE, uW} E₀ E f r T.isoClass t ht, hst₀⟩
  have hχ₀ : (HeckeCharacter.comap e χ).IsTrivialOnNorm E₀ := by
    intro x
    rw [HeckeCharacter.comap_apply, ← ideleClassNorm_equiv e f hcomm]
    exact hχ _
  have hSelf₀ : IsoClass.IsFiniteOrderDeterminantTwist (HeckeCharacter.comap e χ)
      S₀.isoClass S₀.isoClass :=
    cuspidalDeterminantTwistArithmeticComap F₀ F e r S.isoClass S.isoClass χ hSelf
  apply (HeckeCharacter.comapEquiv e).injective
  rw [map_one]
  exact eq_one_of_selfTwist (hPair F₀ E₀) hS₀ hT₀ hBC₀ hχ₀ hSelf₀

/-- In the weak descent fibre of a unitary cusp, every class is a norm-kernel
twist of the supplied unitary descent, and the exponent below the degree is
unique. -/
theorem weakBaseChange_iff_existsUnique_normKernelTwist
    (hPair : CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement.{uV, uW})
    {r : ℕ} {S : CuspidalOperatorRealization F r} {T : CuspidalOperatorRealization E r}
    (hS : HasUnitaryCentralCharacter S) (hT : HasUnitaryCentralCharacter T)
    (hBC : IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass)
    (κ : HeckeCharacter F) (hκ : κ.HasNormKernel E) (c : IsoClass F r) :
    IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c ↔
      ∃! i : Fin (Module.finrank F E),
        IsoClass.IsFiniteOrderDeterminantTwist (κ ^ (i : ℕ)) S.isoClass c := by
  obtain ⟨horder, hall⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).2 κ hκ
  have hnorm (i : ℕ) : (κ ^ i).IsTrivialOnNorm E := isTrivialOnNorm_pow hκ.isTrivialOnNorm i
  refine ⟨fun h => ?_, fun ⟨i, hi, _⟩ =>
    cuspidalWeakBaseChangeNormTwist F E r S.isoClass c T.isoClass _ (hnorm i) hi hBC⟩
  obtain ⟨s, t, hs, ht, hst⟩ := exists_sameResidueDegreePowers hBC h
  obtain ⟨χ, hχ, htw⟩ := cyclicCuspidalFiber F E r S.isoClass c s t hs ht hst
  obtain ⟨i, hi, rfl⟩ := (hall χ).mp hχ
  refine ⟨⟨i, hi⟩, htw, fun j hj => ?_⟩
  have hself := hj.trans htw.symm
  have hchar := eq_one_of_weakBaseChangeSelfTwist hPair hS hT hBC
    (isTrivialOnNorm_mul_inv (hnorm j) (hnorm i)) hself
  exact Fin.ext (pow_injOn_Iio_orderOf (horder.symm ▸ j.isLt) (horder.symm ▸ hi)
    (mul_inv_eq_one.mp hchar))

end Langlands.Automorphic.Unramified
