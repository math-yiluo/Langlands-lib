import Langlands.Automorphic.Unramified.CertifiedStrongBaseChangeSupportReductionStatement
import Langlands.Automorphic.Unramified.TowerSupportTransport
import Langlands.Automorphic.Unramified.HeckeFamilyLocalSupport
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-!
# B6 from strong cyclic base change and certified local cyclic base change

`towerBaseChangeHeckeComponentCertifiedReduction` proves `TowerBaseChangeHeckeComponentCertifiedReductionStatement`. The proof uses
the Euler-polynomial constituent recovery conjunct of `cuspidalSpectralRigidity` at the
two presentation universes of the Hecke endpoints. The totally complex form specializes
the same implication. See the paired Markdown for the argument.
-/

noncomputable section

universe uF uK uV uW

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

namespace PrimeCyclicBaseChangeTower.IsobaricChain

variable {F : Type uF} {K : Type uK} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] {T : PrimeCyclicBaseChangeTower F K}
  [∀ i, CompactSpace (AdeleQuotient (T.level i))] [CompactSpace (AdeleQuotient K)]

/-- The last datum of a chain is the pullback of the terminal datum along `T.topEquiv`. -/
theorem last_eq_arithmeticComap_terminal (D : T.IsobaricChain) :
    D (Fin.last T.length) = D.terminal.arithmeticComap T.topEquiv.toRingEquiv := by
  unfold terminal IsobaricData.arithmeticComap
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id (D (Fin.last T.length))]
  refine Multiset.map_congr rfl fun c _ => ?_
  exact (PositiveRankCuspidalClass.arithmeticComap_arithmeticComap_symm
    T.topEquiv.toRingEquiv c).symm

end PrimeCyclicBaseChangeTower.IsobaricChain

/-- The conclusion of B6 for fixed fields `F`, `K`, using constituent recovery over `K`
at the presentation universes `uV` and `uW` of the two Hecke endpoints. -/
private theorem towerBaseChangeHeckeComponent_of_certified_at
    (hP : CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW})
    (hCert : BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uK, uK})
    {F : Type uF} {K : Type uK} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)]
    (hRigV : CuspidalEulerConstituentRecoveryAt.{uK, uV} K)
    (hRigW : CuspidalEulerConstituentRecoveryAt.{uK, uW} K)
    (T : PrimeCyclicBaseChangeTower F K)
    [∀ i, CompactSpace (AdeleQuotient (T.level i))]
    (D D' : T.IsobaricChain)
    (hDu : D.IsUnitary) (hD'u : D'.IsUnitary)
    (hD : D.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (hD' : D'.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    {r : ℕ} {S S' : CuspidalOperatorRealization F r}
    (hDs : D.StartsAtCuspidal S.isoClass) (hD's : D'.StartsAtCuspidal S'.isoClass)
    {μ μ' : Fin (r + 1) → HeckeCharacter K}
    (hDe : D.EndsAtHeckeFamily.{uF, uK, uV} μ)
    (hD'e : D'.EndsAtHeckeFamily.{uF, uK, uW} μ')
    (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w)
    (hne : ¬ HeckeFamily.SameFiniteComponentsAt μ μ' w.1)
    (P : CuspidalSpectralPresentation.{uF, uV} S)
    (P' : CuspidalSpectralPresentation.{uF, uW} S') :
    (P.localComponent v).isoClass ≠ (P'.localComponent v).isoClass := by
  classical
  intro hPP'
  let p := residuePrime w.1
  have hp : residuePrime w.1 = p := rfl
  -- Certified local maps for the steps of the tower at the places below `w`.
  choose Ch hCh using fun i => hCert p (T.localStep v w hw hp i)
  -- A common support at the bottom, carried to the top.
  obtain ⟨s₀, h₀, h₀'⟩ := T.exists_common_hasLevelSupport_zero hDs hD's v w hp P P' hPP'
  obtain ⟨s, hs, hs'⟩ := T.exists_common_hasLevelSupport_last hP hDu hD'u hD hD' v w hw hp
    Ch (fun i => (hCh i).2) s₀ h₀ h₀'
  -- The terminal data are the data of the rank-one classes of the Hecke characters.
  have hT : D.terminal = IsobaricData.rankOneHeckeData μ :=
    IsobaricData.eq_rankOneHeckeData_of_hasHeckeFamily hRigV hDe
  have hT' : D'.terminal = IsobaricData.rankOneHeckeData μ' :=
    IsobaricData.eq_rankOneHeckeData_of_hasHeckeFamily hRigW hD'e
  have hL : D (Fin.last T.length) =
      (IsobaricData.rankOneHeckeData μ).arithmeticComap T.topEquiv.toRingEquiv := by
    rw [D.last_eq_arithmeticComap_terminal, hT]
  have hL' : D' (Fin.last T.length) =
      (IsobaricData.rankOneHeckeData μ').arithmeticComap T.topEquiv.toRingEquiv := by
    rw [D'.last_eq_arithmeticComap_terminal, hT']
  unfold PrimeCyclicBaseChangeTower.HasLevelSupport at hs hs'
  rw [hL] at hs
  rw [hL'] at hs'
  have hsame := IsobaricData.sameFiniteComponentsAt_of_hasLocalSupercuspidalSupport μ μ'
    T.topEquiv.toRingEquiv (T.placeBelow w.1 (Fin.last T.length))
    ((T.residuePrime_placeBelow w.1 _).trans hp) s hs hs'
  have hplace : finitePlaceEquiv T.topEquiv.toRingEquiv.symm
      (T.placeBelow w.1 (Fin.last T.length)) = w.1 := by
    rw [T.placeBelow_last, arithmeticPlace_inverse, Equiv.symm_apply_apply]
  rw [hplace] at hsame
  exact hne hsame

/-- B6 from strong cyclic base change, given certified local cyclic base change of prime
degree. -/
theorem towerBaseChangeHeckeComponentCertifiedReduction :
    TowerBaseChangeHeckeComponentCertifiedReductionStatement.{uF, uK, uV, uW} :=
  fun hCert hP _F K _ _ _ _ _ _ _ T _ D D' hDu hD'u hD hD' _ _ _ _ _ hDs hD's _ _ _ _ hDe hD'e =>
    towerBaseChangeHeckeComponent_of_certified_at hP hCert
      ((cuspidalSpectralRigidity.{uK, uV}).2.2 K)
      ((cuspidalSpectralRigidity.{uK, uW}).2.2 K)
      T D D' hDu hD'u hD hD' hDs hD's hDe hD'e

/-- The totally complex form: the general implication specialized to totally complex base
fields. -/
theorem towerBaseChangeHeckeComponentCertifiedReductionTC :
    TowerBaseChangeHeckeComponentCertifiedReductionTCStatement.{uF, uK, uV, uW} :=
  fun hCert hP F K _ _ _ _ _ _ _ _ =>
    towerBaseChangeHeckeComponentCertifiedReduction hCert hP F K

end Langlands.Automorphic.Unramified
