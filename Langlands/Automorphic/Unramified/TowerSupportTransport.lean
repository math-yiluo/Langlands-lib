import Langlands.Automorphic.Unramified.TowerPlacesBelow
import Langlands.Automorphic.IsobaricLocalSupportUniverse
import Langlands.Automorphic.CuspidalCommonLocalSupport
import Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement

/-!
# Supercuspidal supports up a prime cyclic tower from strong cyclic base change

Let `T` be a prime cyclic tower of `K/F`, `w` the only place of `K` above a finite place `v` of
`F`, and `D` a unitary chain of successive weak base changes on `T`. Clause N′ of
`CyclicStrongBaseChangeSupportStatement` (Arthur–Clozel III.5.1), applied to each step of the
tower at the places below `w` with a local map certified by σ-lifts, carries a supercuspidal
support `s` of the lower datum to the support `s.bind Ch` of the upper datum. Moving the
presentations of the upper datum back to the universe of the lower data
(`HasLocalSupercuspidalSupport.changeUniverse`), the supports climb the whole tower: two chains
with a common support at the bottom have a common support at the top.
-/

noncomputable section

universe uF uK uV uW

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped NumberField

namespace Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

variable {F : Type uF} {K : Type uK} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] (T : PrimeCyclicBaseChangeTower F K)
  [∀ i, CompactSpace (AdeleQuotient (T.level i))]

/-- The supercuspidal supports at the place below `w` of the level `i`, over the completion of
that level. -/
abbrev LevelSupport (w : FinitePlace K) {p : ℕ} [Fact p.Prime] (hp : residuePrime w = p)
    (i : Fin (T.length + 1)) : Type (uK + 1) :=
  Multiset (Σ k : ℕ,
    Correspondence.SupercuspidalAutomorphicClass.{uK, uK} (T.levelField w hp i) k.succPNat)

/-- The support relation at the place below `w` of the level `i`, with the completion of that
level as `p`-adic field and the identity as identification, for presentations with factors in
the universe `uP`. -/
def HasLevelSupport (D : T.IsobaricChain) (w : FinitePlace K) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w = p) (i : Fin (T.length + 1)) (s : T.LevelSupport w hp i) : Prop :=
  IsobaricData.HasLocalSupercuspidalSupport.{uK, uV, uK, uK} (D i) (T.placeBelow w i)
    ((T.residuePrime_placeBelow w i).trans hp) (T.levelField w hp i)
    (letI := (T.levelField w hp i).algebra
     AlgEquiv.refl) s

/-- Clause N′ of strong cyclic base change at one step of the tower: a support of the lower
datum (presentations in `uV`) gives the support `s.bind Ch` of the upper datum (presentations
in `uW`). -/
theorem hasLevelSupport_succ_of_strongBaseChange
    (hP : CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW})
    {D : T.IsobaricChain} (hDu : D.IsUnitary)
    (hD : D.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (v : FinitePlace F) (w : FinitePlacesAbove K v) (hw : ∀ w' : FinitePlacesAbove K v, w' = w)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime w.1 = p) (i : Fin T.length)
    (Ch : Henniart.Numerical.CyclicBaseChangeMap.{uK, uK} (T.localStep v w hw hp i))
    (hCh : ∀ σ : (T.localStep v w hw hp i).Gal, σ ≠ 1 →
      BaseChange.IsSigmaLiftOnSupercuspidals.{uK, uK} (T.localStep v w hw hp i).embedding Ch σ)
    (s : T.LevelSupport w.1 hp i.castSucc)
    (hs : T.HasLevelSupport.{uF, uK, uV} D w.1 hp i.castSucc s) :
    T.HasLevelSupport.{uF, uK, uW} D w.1 hp i.succ (s.bind fun x => Ch x.1 x.2) := by
  letI := T.stepAlgebra i
  haveI : IsGalois (T.level i.castSucc) (T.level i.succ) := (T.primeCyclic_step i).1
  haveI : IsCyclic (T.level i.succ ≃ₐ[T.level i.castSucc] T.level i.succ) :=
    (T.primeCyclic_step i).2.1
  exact hP.1 p (T.localStep v w hw hp i) Ch hCh (T.level i.castSucc) (T.level i.succ)
    (T.localStep_degree v w hw hp i) (D i.castSucc) (D i.succ) (hDu _) (hDu _) (hD i)
    (T.placeBelow w.1 i.castSucc) ⟨T.placeBelow w.1 i.succ, T.placeBelow_liesOver w.1 i⟩
    (T.placeBelow_unique v w hw i) _ _ _ _ (fun _ => rfl) s hs

/-- Two unitary chains of successive weak base changes with a common support at the place below
`w` of the bottom level have a common support at the place below `w` of the top level. -/
theorem exists_common_hasLevelSupport_last
    (hP : CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW})
    {D D' : T.IsobaricChain} (hDu : D.IsUnitary) (hD'u : D'.IsUnitary)
    (hD : D.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (hD' : D'.IsSuccessiveWeakBaseChange.{uF, uK, uV, uW})
    (v : FinitePlace F) (w : FinitePlacesAbove K v) (hw : ∀ w' : FinitePlacesAbove K v, w' = w)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime w.1 = p)
    (Ch : ∀ i, Henniart.Numerical.CyclicBaseChangeMap.{uK, uK} (T.localStep v w hw hp i))
    (hCh : ∀ i, ∀ σ : (T.localStep v w hw hp i).Gal, σ ≠ 1 →
      BaseChange.IsSigmaLiftOnSupercuspidals.{uK, uK} (T.localStep v w hw hp i).embedding
        (Ch i) σ)
    (s₀ : T.LevelSupport w.1 hp 0)
    (h₀ : T.HasLevelSupport.{uF, uK, uV} D w.1 hp 0 s₀)
    (h₀' : T.HasLevelSupport.{uF, uK, uV} D' w.1 hp 0 s₀) :
    ∃ s : T.LevelSupport w.1 hp (Fin.last T.length),
      T.HasLevelSupport.{uF, uK, uV} D w.1 hp (Fin.last T.length) s ∧
        T.HasLevelSupport.{uF, uK, uV} D' w.1 hp (Fin.last T.length) s := by
  refine Fin.induction (motive := fun i => ∃ s : T.LevelSupport w.1 hp i,
      T.HasLevelSupport.{uF, uK, uV} D w.1 hp i s ∧
        T.HasLevelSupport.{uF, uK, uV} D' w.1 hp i s) ⟨s₀, h₀, h₀'⟩ ?_ (Fin.last T.length)
  rintro i ⟨s, hs, hs'⟩
  refine ⟨s.bind fun x => Ch i x.1 x.2, ?_, ?_⟩
  · exact IsobaricData.HasLocalSupercuspidalSupport.changeUniverse
      (T.hasLevelSupport_succ_of_strongBaseChange hP hDu hD v w hw hp i (Ch i) (hCh i) s hs)
  · exact IsobaricData.HasLocalSupercuspidalSupport.changeUniverse
      (T.hasLevelSupport_succ_of_strongBaseChange hP hD'u hD' v w hw hp i (Ch i) (hCh i) s hs')

section Bottom

variable [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)]

/-- Two chains starting at the one-constituent data of cuspidal realizations `S` and `S'` over
`F`, with presentations `P` and `P'` whose local components at `v` have the same class, have a
common support at the place below `w` of the bottom level. The common irreducible local type of
`S` and `S'` at `v` is pulled back to the bottom level along `T.bottomEquiv`. -/
theorem exists_common_hasLevelSupport_zero
    {D D' : T.IsobaricChain} {r : ℕ} {S S' : CuspidalOperatorRealization F r}
    (hDs : D.StartsAtCuspidal S.isoClass) (hD's : D'.StartsAtCuspidal S'.isoClass)
    (v : FinitePlace F) (w : FinitePlacesAbove K v) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w.1 = p)
    (P : CuspidalSpectralPresentation.{uF, uV} S)
    (P' : CuspidalSpectralPresentation.{uF, uW} S')
    (hPP' : (P.localComponent v).isoClass = (P'.localComponent v).isoClass) :
    ∃ s₀ : T.LevelSupport w.1 hp 0,
      T.HasLevelSupport.{uF, uK, uV} D w.1 hp 0 s₀ ∧
        T.HasLevelSupport.{uF, uK, uV} D' w.1 hp 0 s₀ := by
  let e := T.bottomEquiv.toRingEquiv
  have hve : finitePlaceEquiv e.symm (T.placeBelow w.1 0) = v := by
    rw [T.placeBelow_zero v w, Langlands.Automorphic.arithmeticPlace_inverse,
      Equiv.symm_apply_apply]
  have hEq : Nonempty ((P.localComponent v).representation.Equiv
      (P'.localComponent v).representation) :=
    ((P.localComponent v).isoClass_eq_iff _).mp hPP'
  have hEq₀ := CuspidalSpectralPresentation.arithmeticComap_localComponent_equiv_of_equiv
    P P' e (T.placeBelow w.1 0) (by rw [hve]; exact hEq)
  obtain ⟨s, hs, hs'⟩ :=
    IsobaricData.exists_common_hasLocalSupercuspidalSupport_ofCuspidal.{uK, uV, uW, uV, uK}
      (P.arithmeticComap e) (P'.arithmeticComap e) (T.placeBelow w.1 0) hEq₀
      ((T.residuePrime_placeBelow w.1 0).trans hp)
  have hD0 : D 0 = IsobaricData.ofCuspidal
      (PositiveRankCuspidalClass.ofFixedRank (S.arithmeticComap e).isoClass) := by
    rw [hDs.trans (IsobaricData.arithmeticComap_ofCuspidal _ _),
      PositiveRankCuspidalClass.arithmeticComap_ofFixedRank]
    rfl
  have hD'0 : D' 0 = IsobaricData.ofCuspidal
      (PositiveRankCuspidalClass.ofFixedRank (S'.arithmeticComap e).isoClass) := by
    rw [hD's.trans (IsobaricData.arithmeticComap_ofCuspidal _ _),
      PositiveRankCuspidalClass.arithmeticComap_ofFixedRank]
    rfl
  refine ⟨s, ?_, ?_⟩
  · unfold HasLevelSupport
    rw [hD0]
    exact hs
  · unfold HasLevelSupport
    rw [hD'0]
    exact hs'

end Bottom

end Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower
