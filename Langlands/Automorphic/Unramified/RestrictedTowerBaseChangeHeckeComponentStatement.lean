import Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentStatement
import Langlands.Automorphic.SupercuspidalComponent

/-!
# The tower comparison of Hecke components, restricted to supercuspidal chains

The comparison B6 (`TowerBaseChangeHeckeComponentStatement`) of the local components at a
finite place `v` of two cuspidal realizations with the components, at the place `w` above
`v`, of the Hecke families at which their chains of weak base changes along a prime cyclic
tower end, restricted to chains in which every constituent at every level is supercuspidal
at every place above `v` (`IsobaricChain.IsSupercuspidalAbove`), and to supercuspidal
compared components. The conclusion is that of B6.

The module defines the restricted statement and proves that B6 implies it.
-/

noncomputable section

universe uF uK uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization

namespace PrimeCyclicBaseChangeTower.IsobaricChain

variable {F : Type uF} {K : Type uK} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] {T : PrimeCyclicBaseChangeTower F K}
  [∀ i, CompactSpace (AdeleQuotient (T.level i))]

/-- Every constituent of the chain, at every level, has a supercuspidal component at every
place of that level above the finite place `v` of the base field. -/
def IsSupercuspidalAbove (D : T.IsobaricChain) (v : FinitePlace F) : Prop :=
  ∀ (i : Fin (T.length + 1)) (c : PositiveRankCuspidalClass (T.level i)), c ∈ D i →
    ∀ u : FinitePlace (T.level i), u.asIdeal.LiesOver v.asIdeal →
      c.2.HasSupercuspidalComponent.{uK, uV} u

end PrimeCyclicBaseChangeTower.IsobaricChain

/-- Restricted B6. Let `T` be a prime cyclic tower from `F` to `K`, `v` a finite place of
`F` with a single place `w` of `K` above it, and `D`, `D'` unitary chains of successive
weak base changes along `T` all of whose constituents are supercuspidal at the places above
`v`. If the chains start at cuspidal realizations `S`, `S'` of `GL_(r+1)` with unitary
central characters and end at unitary Hecke families `μ`, `μ'` whose components at `w` do
not agree after any reindexing, then the components of `S` and `S'` at `v`, if
supercuspidal, are not isomorphic. -/
def RestrictedTowerBaseChangeHeckeComponentStatement : Prop :=
  ∀ (F : Type uF) (K : Type uK) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)]
    (T : PrimeCyclicBaseChangeTower F K)
    [∀ i, CompactSpace (AdeleQuotient (T.level i))]
    (D D' : T.IsobaricChain),
    D.IsUnitary → D'.IsUnitary →
    D.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW} →
    D'.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW} →
    ∀ (r : ℕ) (S S' : CuspidalOperatorRealization F r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S' →
      D.StartsAtCuspidal S.isoClass → D'.StartsAtCuspidal S'.isoClass →
      ∀ (μ μ' : Fin (r + 1) → HeckeCharacter K),
        (∀ i, (μ i).IsUnitary) → (∀ i, (μ' i).IsUnitary) →
        D.EndsAtHeckeFamily.{uF, uK, uV} μ →
        D'.EndsAtHeckeFamily.{uF, uK, uW} μ' →
        ∀ (v : FinitePlace F) (w : FinitePlacesAbove K v),
          (∀ w' : FinitePlacesAbove K v, w' = w) →
          D.IsSupercuspidalAbove.{uF, uK, uV} v → D'.IsSupercuspidalAbove.{uF, uK, uW} v →
          ¬ HeckeFamily.SameFiniteComponentsAt μ μ' w.1 →
          ∀ (P : CuspidalSpectralPresentation.{uF, uV} S)
            (P' : CuspidalSpectralPresentation.{uF, uW} S'),
            (P.localComponent v).IsSupercuspidal →
            (P'.localComponent v).IsSupercuspidal →
            (P.localComponent v).isoClass ≠ (P'.localComponent v).isoClass

/-- B6 implies restricted B6, which only adds hypotheses. -/
theorem restrictedTowerBaseChangeHeckeComponent_of_towerBaseChangeHeckeComponent
    (h : TowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}) :
    RestrictedTowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW} := by
  intro F K _ _ _ _ _ _ _ T _ D D' hD hD' hDs hD's r S S' hS hS' h0 h0' μ μ' hμ hμ'
    hend hend' v w hw _ _ hne P P' _ _
  exact h F K T D D' hD hD' hDs hD's r S S' hS hS' h0 h0' μ μ' hμ hμ' hend hend' v w hw hne
    P P'

end Langlands.Automorphic.Unramified
