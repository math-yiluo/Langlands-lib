import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationWith
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceProof
import Langlands.Representation.Archimedean.ComplexStandardPermutationProof
import Langlands.Global.RankinSelberg.ComplexPlaceContragredientParameterProof
import Langlands.Global.Factors.CuspidalArchimedeanBlockModels
import Langlands.Global.Factors.CuspidalPairEisensteinSeries

/-!
# Normalization data of the two-block swap at a complex place

Langlands parameters of an irreducible complex standard block, the normalizing factors they
define, and the normalization data of the two-block swap of the complex standard blocks of the
place parameters of two cuspidal realizations. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.LocalFactor.Archimedean.ComplexCharacterData

/-- The parameter-system dual of the inverse character is the character itself. -/
theorem inv_inverse (d : ComplexCharacterData) : d.inv.inverse = d := by
  cases d with
  | mk ch p e h =>
    simp only [inv, inverse, neg_neg, mk.injEq, and_true]
    refine ContinuousMonoidHom.ext fun z => ?_
    change ((ch z)⁻¹)⁻¹ = ch z
    exact inv_inv _

end Langlands.LocalFactor.Archimedean.ComplexCharacterData

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Automorphic
open Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Langlands parameters of an irreducible complex standard block -/

private theorem exists_complexLanglandsOrdered_perm (ds : List ComplexCharacterData) :
    ∃ es, ds.Perm es ∧ es.Pairwise fun d e => e.exponent.re ≤ d.exponent.re := by
  let le (x y : ComplexCharacterData) := decide (y.exponent.re ≤ x.exponent.re)
  refine ⟨ds.mergeSort le, (List.mergeSort_perm _ _).symm, ?_⟩
  exact (List.pairwise_mergeSort (le := le)
    (fun _ _ _ hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
    (fun a b => by
      simpa only [le, Bool.or_eq_true, decide_eq_true_eq] using
        (le_total b.exponent.re a.exponent.re)) ds).imp
      fun hab => of_decide_eq_true hab

/-- Every Langlands parameter of an irreducible admissible complex standard block of `ds` is a
permutation of `ds`. -/
theorem perm_of_isComplexLanglandsParameter {n : ℕ} {ds es : List ComplexCharacterData}
    (hn : 0 < n) (hlen : ds.length = n)
    (hb : (complexStandardBlock n ds hn hlen).IsIrreducibleAdmissible)
    (he : IsComplexLanglandsParameter (complexStandardBlock n ds hn hlen) es) : es.Perm ds := by
  obtain ⟨es₀, hp, hord⟩ := exists_complexLanglandsOrdered_perm ds
  obtain ⟨T, hT, hTi⟩ := complexStandardPermutation n ds es₀ hlen hp.symm hb.1
  have hT0 : T ≠ 0 := by
    let : Nontrivial (complexStandardBlock n ds hn hlen).KFinite := hb.1.1
    intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : (complexStandardBlock n ds hn hlen).KFinite)
    obtain ⟨g, rfl⟩ := hT.2 f
    exact hf (by rw [h, LinearMap.zero_apply])
  have h₀ : IsComplexLanglandsParameter (complexStandardBlock n ds hn hlen) es₀ :=
    ⟨hp.length_eq.symm.trans hlen, hord, T, hT0, hTi⟩
  exact ((complexLanglandsParameter_perm hb h₀ he).symm.trans hp.symm)

/-! ### Normalizing factors of Langlands parameters -/

/-- The complex normalizing factors depend on the block parameters only up to permutation of
each list. -/
theorem complexNormalizingFactors_eq_of_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    {ds es : Fin m → List complexParameterSystem.Param} (h : ∀ i, (ds i).Perm (es i)) :
    normalizingNumerator complexParameterSystem σ ds =
        normalizingNumerator complexParameterSystem σ es ∧
      ∀ a, normalizingDenominator complexParameterSystem σ ds a =
        normalizingDenominator complexParameterSystem σ es a := by
  have hL (i j : Fin m) :
      complexParameterSystem.pairL (ds i) ((ds j).map complexParameterSystem.dual) =
        complexParameterSystem.pairL (es i) ((es j).map complexParameterSystem.dual) :=
    complexPairLFactor_perm (h i) ((h j).map _)
  have hε (i j : Fin m) (a : ℂˣ) (z : ℂ) :
      complexParameterSystem.pairEpsilon (ds i) ((ds j).map complexParameterSystem.dual) a z =
        complexParameterSystem.pairEpsilon (es i) ((es j).map complexParameterSystem.dual) a z :=
    complexPairEpsilon_perm (h i) ((h j).map _) a _ _ z
  refine ⟨funext fun s => Finset.prod_congr rfl fun ij _ => ?_,
    fun a => funext fun s => Finset.prod_congr rfl fun ij _ => ?_⟩
  · rw [hL]
  · rw [hL, hε]

/-- Langlands parameters of irreducible admissible blocks of `GL_N(ℂ)` define the same
normalizing factors. -/
theorem complexNormalizingFactors_eq_of_isBlockParameters {N : ℕ} {B : BlockShape N}
    {π : Blocks ℂ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ds es : Fin B.length → List complexParameterSystem.Param}
    (hds : IsBlockParameters complexParameterSystem π ds)
    (hes : IsBlockParameters complexParameterSystem π es) (σ : Equiv.Perm (Fin B.length)) :
    normalizingNumerator complexParameterSystem σ ds =
        normalizingNumerator complexParameterSystem σ es ∧
      ∀ a, normalizingDenominator complexParameterSystem σ ds a =
        normalizingDenominator complexParameterSystem σ es a :=
  ⟨(complex_normalizingFactors_eq hπ σ 1 ds es hds hes).1,
    fun a => (complex_normalizingFactors_eq hπ σ a ds es hds hes).2⟩

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.GeneralLinearResidual

open NumberField
open Langlands.Archimedean Langlands.Automorphic Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean
open Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two complex standard blocks of the lists `ds` and `dds`, of lengths `r + 1` and
`t + 1`. -/
def complexStandardPairBlocks (r t : ℕ) (ds dds : List ComplexCharacterData)
    (hds : ds.length = r + 1) (hdds : dds.length = t + 1) :
    Blocks ℂ (CuspidalPairEisenstein.blockShape r t) :=
  Fin.cons (complexStandardBlock (r + 1) ds r.succ_pos hds)
    (Fin.cons (complexStandardBlock (t + 1) dds t.succ_pos hdds) finZeroElim)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- The two complex standard blocks of complex place parameters of cuspidal realizations are
irreducible and admissible. -/
theorem complexStandardPairBlocks_isIrreducibleAdmissible (T : CuspidalOperatorRealization F r)
    (Td : CuspidalOperatorRealization F t)
    (v : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v})
    {ds dds : List ComplexCharacterData}
    (hds : T.realization.HasComplexPlaceParameter v ds)
    (hdds : Td.realization.HasComplexPlaceParameter v dds) :
    ∀ i, (complexStandardPairBlocks r t ds dds hds.1 hdds.1 i).IsIrreducibleAdmissible := by
  have h : ∀ i : Fin 2,
      (complexStandardPairBlocks r t ds dds hds.1 hdds.1 i).IsIrreducibleAdmissible := by
    intro i
    fin_cases i
    · exact T.isIrreducibleAdmissible_complexStandardBlock v hds
    · exact Td.isIrreducibleAdmissible_complexStandardBlock v hdds
  exact h

/-- At a complex place `v`, let `ds`, `dds`, `es` be place parameters of the cuspidal
realizations `T`, `Td`, `T'`, with `Td` contragredient to `T'`. For the two complex standard
blocks of `ds` and `dds` there are Langlands parameters `ps`, a presentation `P₀` of
`M(τ, π, ·)` and a presentation `P` of `N(τ, π, ·)` with these witnesses, for the additive
character `ψ_a`. The parameters are permutations of `ds` and `dds`, and the pair `L`- and
`ε`-factors of `(ps 0, (ps 1)^∨)` are those of `(ds, es)`. -/
theorem exists_complexBlockSwapNormalizationData (T : CuspidalOperatorRealization F r)
    (T' Td : CuspidalOperatorRealization F t)
    (hTd : Td.realization.IsContragredientOf T'.realization)
    (v : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v})
    {ds dds es : List ComplexCharacterData}
    (hds : T.realization.HasComplexPlaceParameter v ds)
    (hdds : Td.realization.HasComplexPlaceParameter v dds)
    (hes : T'.realization.HasComplexPlaceParameter v es) (a : ℂˣ) :
    ∃ (ps : Fin 2 → List complexParameterSystem.Param)
      (P₀ P : MeromorphicFamily (complexStandardPairBlocks r t ds dds hds.1 hdds.1)
        (permutedBlocks (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
          (complexStandardPairBlocks r t ds dds hds.1 hdds.1)) id
        (permutedParameter (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)))),
      IsNormalizedPresentationWith complexParameterSystem a
          (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
          (complexStandardPairBlocks r t ds dds hds.1 hdds.1) ps P₀ P ∧
        (ps 0).Perm ds ∧ (ps 1).Perm dds ∧
        complexPairLFactor (ps 0) ((ps 1).map ComplexCharacterData.inverse) =
          complexPairLFactor ds es ∧
        ∀ (c : NNReal) (hc : 0 < c) (z : ℂ),
          complexPairEpsilon (ps 0) ((ps 1).map ComplexCharacterData.inverse) a c hc z =
            complexPairEpsilon ds es a c hc z := by
  have hπ := complexStandardPairBlocks_isIrreducibleAdmissible T Td v hds hdds
  have hex :=
    exists_complexBlockParameters (π := complexStandardPairBlocks r t ds dds hds.1 hdds.1) hπ
  obtain ⟨ps, hps⟩ := hex
  have hU : UnnormalizedPresentationExistenceFor ℂ := unnormalizedPresentationExistence.2
  have hex2 := exists_complexNormalizedPresentationWith
    (π := complexStandardPairBlocks r t ds dds hds.1 hdds.1) hU a hπ hps
    (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
  obtain ⟨P₀, P, hP⟩ := hex2
  have hp0 : IsComplexLanglandsParameter (complexStandardBlock (r + 1) ds r.succ_pos hds.1)
      (ps (0 : Fin 2)) := hps (0 : Fin 2)
  have hp1 : IsComplexLanglandsParameter (complexStandardBlock (t + 1) dds t.succ_pos hdds.1)
      (ps (1 : Fin 2)) := hps (1 : Fin 2)
  have h0 : (ps (0 : Fin 2)).Perm ds :=
    perm_of_isComplexLanglandsParameter r.succ_pos hds.1
      (T.isIrreducibleAdmissible_complexStandardBlock v hds) hp0
  have h1 : (ps (1 : Fin 2)).Perm dds :=
    perm_of_isComplexLanglandsParameter t.succ_pos hdds.1
      (Td.isIrreducibleAdmissible_complexStandardBlock v hdds) hp1
  have hd : dds.Perm (es.map ComplexCharacterData.inv) :=
    complexPlaceContragredientParameter F t T' Td hTd v es dds hes hdds
  have h1' : ((ps (1 : Fin 2)).map ComplexCharacterData.inverse).Perm es := by
    have := (h1.trans hd).map ComplexCharacterData.inverse
    simpa only [List.map_map, Function.comp_def, ComplexCharacterData.inv_inverse,
      List.map_id'] using this
  exact ⟨ps, P₀, P, hP, h0, h1, complexPairLFactor_perm h0 h1',
    fun c hc z => complexPairEpsilon_perm h0 h1' a c hc z⟩

end Langlands.Global.GeneralLinearResidual
