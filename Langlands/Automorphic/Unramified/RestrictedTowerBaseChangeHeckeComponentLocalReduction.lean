import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement
import Langlands.Automorphic.Unramified.RestrictedTowerLocalConstituents
import Langlands.Automorphic.Unramified.FiniteConstituentsArithmeticTransport
import Langlands.Automorphic.Unramified.FiniteConstituentsHeckeEndpoint
import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof
import Langlands.Global.AdelicFunctoriality.FinitePlaceEquivUnder

/-! # The tower comparison from the adjacent-step comparison -/

noncomputable section

set_option autoImplicit false

universe uF uK uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open IsDedekindDomain
open scoped NumberField

namespace PrimeCyclicBaseChangeTower

variable {F : Type uF} {K : Type uK}
  [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (T : PrimeCyclicBaseChangeTower F K)
  {v : FinitePlace F} (w : FinitePlacesAbove K v)

omit [NumberField F] in
private theorem levelPlace_bottom_eq :
    finitePlaceEquiv T.bottomEquiv.toRingEquiv.symm (T.levelPlace w 0) = v := by
  have hcompat (x : T.level 0) :
      algebraMap F K (T.bottomEquiv x) = algebraMap (T.level 0) K x := by
    have h := T.bottomEquiv.symm.commutes (T.bottomEquiv x)
    rw [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at h
    conv_rhs => rw [h]
    exact IsScalarTower.algebraMap_apply F (T.level 0) K _
  have hw : w.1.under (𝓞 F) = v := HeightOneSpectrum.ext w.2.over.symm
  have h := finitePlaceEquiv_under T.bottomEquiv.toRingEquiv hcompat w.1
  rw [hw] at h
  calc
    _ = finitePlaceEquiv T.bottomEquiv.toRingEquiv.symm (finitePlaceEquiv T.bottomEquiv.toRingEquiv v) :=
      congrArg (finitePlaceEquiv T.bottomEquiv.toRingEquiv.symm) h.symm
    _ = v := by rw [arithmeticPlace_inverse, Equiv.symm_apply_apply]

omit [NumberField F] in
private theorem levelPlace_top_eq :
    finitePlaceEquiv T.topEquiv.symm.toRingEquiv.symm w.1 = T.levelPlace w (Fin.last T.length) := by
  have hcompat (x : T.level (Fin.last T.length)) :
      algebraMap K K (T.topEquiv x) = algebraMap (T.level (Fin.last T.length)) K x := rfl
  have hw : w.1.under (𝓞 K) = w.1 := by
    apply HeightOneSpectrum.ext
    simp [HeightOneSpectrum.under_asIdeal, Ideal.under]
  have h := finitePlaceEquiv_under T.topEquiv.toRingEquiv hcompat w.1
  exact (congrArg (finitePlaceEquiv T.topEquiv.toRingEquiv) hw).symm.trans h

end PrimeCyclicBaseChangeTower

set_option maxHeartbeats 1500000 in
/-- Transport the comparison at the bottom into the tower and read the
character multiset at the top after applying the adjacent step at every level. -/
theorem restrictedTowerBaseChangeHeckeComponentLocalReduction :
    RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement.{uF, uK, uV, uW} := by
  intro hStep F K _ _ _ _ _ _ _ T _ D D' hD hD' hb hb' r S S' _ _ hStart hStart'
    μ μ' _ _ hEnd hEnd' v w hw hs hs' hne P P' hP hP' he
  obtain ⟨hp, _, _⟩ := hP
  obtain ⟨hp', _, _⟩ := hP'
  let A := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)
  let B := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S'.isoClass)
  have hLocal : S.isoClass.finiteLocalClass v = S'.isoClass.finiteLocalClass v :=
    (CuspidalOperatorRealization.finiteLocalClass_isoClass S P v hp).trans
      (he.trans (CuspidalOperatorRealization.finiteLocalClass_isoClass S' P' v hp').symm)
  have hBase : A.localConstituentsAt v = B.localConstituentsAt v :=
    congrArg (fun c => ({⟨r, c⟩} : Multiset (FiniteLocalConstituentClass v))) hLocal
  have hBottom := IsobaricData.localConstituentsAt_eq_arithmeticComap
    T.bottomEquiv.toRingEquiv (T.levelPlace w 0) (D := A) (D' := B)
    (by rwa [T.levelPlace_bottom_eq w])
  have h₀ : (D 0).localConstituentsAt (T.levelPlace w 0) =
      (D' 0).localConstituentsAt (T.levelPlace w 0) := by
    change D 0 = A.arithmeticComap T.bottomEquiv.toRingEquiv at hStart
    change D' 0 = B.arithmeticComap T.bottomEquiv.toRingEquiv at hStart'
    rw [hStart, hStart']
    exact hBottom
  have hTop := T.localConstituentsAt_eq_along w hStep D D' hD hD' hb hb' hw hs hs' h₀
    (Fin.last T.length)
  have hEndLocal : D.terminal.localConstituentsAt w.1 = D'.terminal.localConstituentsAt w.1 :=
    IsobaricData.localConstituentsAt_eq_arithmeticComap T.topEquiv.symm.toRingEquiv w.1
      (by rw [T.levelPlace_top_eq w]; exact hTop)
  exact hne (sameFiniteComponentsAt_of_localConstituentsAt_eq hEnd hEnd' w.1 hEndLocal)

end Langlands.Automorphic.Unramified
