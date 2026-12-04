import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsStatement
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement
import Langlands.Global.Arithmetic.HarrisUniquePlace

/-! # Propagation of local constituent multisets along the prime cyclic tower -/

noncomputable section

set_option autoImplicit false

universe uF uK uV uW

namespace Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower

open Langlands.Global Langlands.Global.AdelicFunctoriality
open IsDedekindDomain
open scoped NumberField

variable {F : Type uF} {K : Type uK}
  [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (T : PrimeCyclicBaseChangeTower F K)
  {v : FinitePlace F} (w : FinitePlacesAbove K v)

/-- The place at a level of the tower below the given top place. -/
abbrev levelPlace (i : Fin (T.length + 1)) : FinitePlace (T.level i) :=
  w.1.under (𝓞 (T.level i))

omit [NumberField F] in
theorem levelPlace_liesOver (i : Fin (T.length + 1)) :
    (T.levelPlace w i).asIdeal.LiesOver v.asIdeal := by
  constructor
  change v.asIdeal = (w.1.asIdeal.under (𝓞 (T.level i))).under (𝓞 F)
  rw [Ideal.under_under]
  exact w.2.over

set_option maxHeartbeats 1500000 in
theorem levelPlace_step (hw : ∀ w' : FinitePlacesAbove K v, w' = w) (i : Fin T.length) :
    letI := T.stepAlgebra i
    ∃ (q : FinitePlacesAbove (T.level i.succ) (T.levelPlace w i.castSucc)),
      q.1 = T.levelPlace w i.succ ∧
      ∀ q' : FinitePlacesAbove (T.level i.succ) (T.levelPlace w i.castSucc), q' = q := by
  let L := T.level i.castSucc
  let U := T.level i.succ
  let : Algebra L U := T.stepAlgebra i
  let : IsScalarTower L U K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAbove : (T.levelPlace w i.succ).asIdeal.LiesOver (T.levelPlace w i.castSucc).asIdeal := by
    constructor
    change w.1.asIdeal.under (𝓞 L) = (w.1.asIdeal.under (𝓞 U)).under (𝓞 L)
    rw [Ideal.under_under]
  refine ⟨⟨T.levelPlace w i.succ, hAbove⟩, rfl, ?_⟩
  have hUnique : Harris.HasUniquePlaceAbove K v := by
    intro x y hx hy
    exact congrArg Subtype.val ((hw ⟨x, hx⟩).trans (hw ⟨y, hy⟩).symm)
  have hSub : Subsingleton (FinitePlacesAbove U v) :=
    Harris.finitePlacesAbove_subsingleton v hUnique
  intro q'
  let := q'.2
  let := T.levelPlace_liesOver w i.castSucc
  have hqv : q'.1.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans q'.1.asIdeal (T.levelPlace w i.castSucc).asIdeal v.asIdeal
  exact Subtype.ext (congrArg (fun q : FinitePlacesAbove U v => q.1)
    (hSub.elim ⟨q'.1, hqv⟩ ⟨T.levelPlace w i.succ, T.levelPlace_liesOver w i.succ⟩))

variable [∀ i, CompactSpace (AdeleQuotient (T.level i))]

/-- The adjacent-step comparison propagates lower equality to every level. -/
theorem localConstituentsAt_eq_along
    (hStep : IsobaricWeakBaseChangeLocalConstituentsStatement.{uK, uK, uV, uW})
    (D D' : T.IsobaricChain) (hD : D.IsUnitary) (hD' : D'.IsUnitary)
    (hb : D.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (hb' : D'.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w)
    (hs : D.IsSupercuspidalAbove.{uF, uK, uV} v)
    (hs' : D'.IsSupercuspidalAbove.{uF, uK, uW} v)
    (h₀ : (D 0).localConstituentsAt (T.levelPlace w 0) =
      (D' 0).localConstituentsAt (T.levelPlace w 0)) :
    ∀ i, (D i).localConstituentsAt (T.levelPlace w i) =
      (D' i).localConstituentsAt (T.levelPlace w i) := by
  refine Fin.induction (motive := fun i =>
    (D i).localConstituentsAt (T.levelPlace w i) =
      (D' i).localConstituentsAt (T.levelPlace w i)) h₀ ?_
  intro i ih
  let := T.stepAlgebra i
  have hC := T.primeCyclic_step i
  let : IsGalois (T.level i.castSucc) (T.level i.succ) := hC.1
  let : IsCyclic (T.level i.succ ≃ₐ[T.level i.castSucc] T.level i.succ) := hC.2.1
  obtain ⟨q, hq, huniq⟩ := T.levelPlace_step w hw i
  have hsc (j : Fin (T.length + 1)) (c : PositiveRankCuspidalClass (T.level j))
      (hc : c ∈ D j) := hs j c hc (T.levelPlace w j) (T.levelPlace_liesOver w j)
  have hsc' (j : Fin (T.length + 1)) (c : PositiveRankCuspidalClass (T.level j))
      (hc : c ∈ D' j) := hs' j c hc (T.levelPlace w j) (T.levelPlace_liesOver w j)
  have h := hStep (T.level i.castSucc) (T.level i.succ)
    (D i.castSucc) (D' i.castSucc) (D i.succ) (D' i.succ)
    (hD i.castSucc) (hD' i.castSucc) (hD i.succ) (hD' i.succ)
    (hb i) (hb' i) (T.levelPlace w i.castSucc) q huniq
    (hsc i.castSucc) (hsc' i.castSucc)
    (by simpa only [hq] using hsc i.succ) (by simpa only [hq] using hsc' i.succ) ih
  rwa [hq] at h

end Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower
