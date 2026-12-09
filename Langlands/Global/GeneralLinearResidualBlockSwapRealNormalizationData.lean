import Langlands.Representation.NormalizedIntertwining.Archimedean.RealParameterCocycle
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Global.RankinSelberg.RealOrdinaryGenerationPermutation
import Langlands.Global.RankinSelberg.RealStandardIntertwinerPairLProof
import Langlands.Global.RankinSelberg.RealStandardPairingPairLProof
import Langlands.Global.RankinSelberg.RealPlaceContragredientReduction
import Langlands.Global.Factors.CuspidalArchimedeanBlockModels
import Langlands.Global.Factors.CuspidalPairEisensteinSeries
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationWith

/-!
# Normalization data of the two-block swap at a real place

Langlands parameters of an irreducible real standard block, the normalizing factors they
define, and the normalization data of the two-block swap of the real standard blocks of the
place parameters of two cuspidal realizations. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Automorphic
open Langlands.LocalFactor.Archimedean Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Std" => realStandardKFinite

/-! ### Langlands parameters of an irreducible real standard block -/

private theorem exists_langlandsOrdered_perm (ds : List RealBlock) :
    ∃ es, ds.Perm es ∧ Langlands.Archimedean.IsRealLanglandsOrdered es := by
  let le (x y : RealBlock) := decide (realBlockExponent y ≤ realBlockExponent x)
  refine ⟨ds.mergeSort le, (List.mergeSort_perm _ _).symm, ?_⟩
  exact (List.pairwise_mergeSort (le := le)
    (fun _ _ _ hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
    (fun a b => by
      simpa only [le, Bool.or_eq_true, decide_eq_true_eq] using
        (le_total (realBlockExponent b) (realBlockExponent a))) ds).imp
      fun hab => of_decide_eq_true hab

/-- A bijective intertwiner onto an irreducible real standard module has an irreducible
source. -/
theorem isIrreducibleRealStandardGKModule_of_bijective {n : ℕ} {ds es : List RealBlock}
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    {T : Std n es →ₗ[ℂ] Std n ds} (hT : Function.Bijective T)
    (hTi : IsRealStandardIntertwiner n (realStandardRep n ds) (realStandardLie n ds) es T) :
    IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es) := by
  let : Nontrivial (Std n ds) := hirr.1
  refine ⟨hT.2.nontrivial, fun U hK hL => ?_⟩
  have hEq := hirr.2 (U.map T)
    (fun k _ h => by
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨_, hK k x hx, hTi.map_realStandardRep k x⟩)
    (fun X _ h => by
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨_, hL X x hx, hTi.map_realStandardLie X x⟩)
  have hinj := Submodule.map_injective_of_injective hT.1
  rcases hEq with h | h
  · exact Or.inl (hinj (h.trans (by simp)))
  · exact Or.inr (hinj (h.trans (by rw [Submodule.map_top, LinearMap.range_eq_top.mpr hT.2])))

/-- A surjective intertwiner onto a nontrivial module is nonzero. -/
private theorem ne_zero_of_surjective {n : ℕ} {ds es : List RealBlock}
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    {T : Std n es →ₗ[ℂ] Std n ds} (hT : Function.Surjective T) : T ≠ 0 := by
  let : Nontrivial (Std n ds) := hirr.1
  intro h
  obtain ⟨f, hf⟩ := exists_ne (0 : Std n ds)
  obtain ⟨g, rfl⟩ := hT f
  exact hf (by rw [h, LinearMap.zero_apply])

/-- Any two Langlands parameters of an irreducible admissible block of `GL_n(ℝ)` are
permutations of each other (uniqueness of the Langlands quotient data). -/
theorem perm_of_isRealLanglandsParameter {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) {ds es : List RealBlock}
    (hd : IsRealLanglandsParameter b ds) (he : IsRealLanglandsParameter b es) : ds.Perm es := by
  obtain ⟨hdn, hdo, hdp, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, hep, E, hE0, hE⟩ := he
  exact realLanglandsQuotientUnique n b.KFinite b.gkRep b.gkLie ds es A E
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hdn hen hdo heo hdp hep hA0 hA hE0 hE

/-- If the real standard module of `ds` is irreducible, the standard module of every Langlands
parameter `es` of the block `realStandardBlock n ds` maps bijectively and equivariantly onto
the standard module of `ds`. -/
theorem exists_bijective_of_isRealLanglandsParameter {n : ℕ} {ds es : List RealBlock}
    (hr : realRank ds = n)
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    (he : IsRealLanglandsParameter (realStandardBlock n ds) es) :
    ∃ T : Std n es →ₗ[ℂ] Std n ds, Function.Bijective T ∧
      IsRealStandardIntertwiner n (realStandardRep n ds) (realStandardLie n ds) es T := by
  let ds' := ds.flatMap realBlockNormalize
  have hM : realStandardModule n ds' = realStandardModule n ds :=
    realStandardModule_flatMap_normalize n ds
  have hirr' := isIrreducibleGKModule_of_realStandardModule_eq hirr hM.symm
  have hr' : realRank ds' = n := (realRank_flatMap_normalize ds).trans hr
  obtain ⟨es₀, hp, hord⟩ := exists_langlandsOrdered_perm ds'
  have hr₀ : realRank es₀ = n := (realRank_perm hp).symm.trans hr'
  obtain ⟨T₀, hT₀, hT₀i⟩ := realStandardEquiv_of_perm_irreducible hp hr' hirr'
  obtain ⟨E, hEs, hE⟩ := RealSurjectiveIntertwinerExists.of_eq hM
  have hEi : Function.Injective E := by
    have hker := hE.isGKSubmodule_ker
    rcases hirr'.2 _ hker.1 hker.2 with h | h
    · exact LinearMap.ker_eq_bot.mp h
    · exact (ne_zero_of_surjective hirr hEs (LinearMap.ker_eq_top.mp h)).elim
  have hB₀ : Function.Bijective (E ∘ₗ T₀) := ⟨hEi.comp hT₀.1, hEs.comp hT₀.2⟩
  have hB₀i : IsRealStandardIntertwiner n (realStandardRep n ds) (realStandardLie n ds) es₀
      (E ∘ₗ T₀) := hT₀i.comp_standard hE
  have hpos₀ : ∀ d : ComplexCharacterData, RealBlock.induced d ∈ es₀ → 0 < d.weight :=
    fun d hd => weight_pos_of_mem_flatMap_normalize (hp.mem_iff.mpr hd)
  have hb : (realStandardBlock n ds).IsIrreducibleAdmissible := ⟨hirr, realStandardAdmissible n ds⟩
  have hperm : es₀.Perm es := perm_of_isRealLanglandsParameter hb
    ⟨hr₀, hord, hpos₀, E ∘ₗ T₀, ne_zero_of_surjective hirr hB₀.2, hB₀i⟩ he
  obtain ⟨T₁, hT₁, hT₁i⟩ := realStandardEquiv_of_perm_irreducible hperm hr₀
    (isIrreducibleRealStandardGKModule_of_bijective hirr hB₀ hB₀i)
  exact ⟨(E ∘ₗ T₀) ∘ₗ T₁, hB₀.comp hT₁, hT₁i.comp_standard hB₀i⟩

/-- For an irreducible real standard module of `ds`, a Langlands parameter `es` of its block
has the pair `L`-factor denominators of `ds` against every list of real blocks, in either
slot. -/
theorem realPairLFactor_denominator_of_isRealLanglandsParameter {n : ℕ}
    {ds es : List RealBlock} (hr : realRank ds = n)
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    (he : IsRealLanglandsParameter (realStandardBlock n ds) es) (xs : List RealBlock) :
    (realPairLFactor es xs).denominator = (realPairLFactor ds xs).denominator ∧
      (realPairLFactor xs es).denominator = (realPairLFactor xs ds).denominator := by
  obtain ⟨T, hT, hTi⟩ := exists_bijective_of_isRealLanglandsParameter hr hirr he
  exact realStandardIntertwinerPairL n es ds he.1 hr
    (isIrreducibleRealStandardGKModule_of_bijective hirr hT hTi) hirr T hTi
    (ne_zero_of_surjective hirr hT.2) xs

/-- Let the real standard modules of `es` and `dds` be irreducible and carry a nonzero
invariant pairing. For a Langlands parameter `ps` of the block of `dds`, the pair `L`-factors
of `xs` against `ps.map dualBlock` and against `es` have the same denominator. -/
theorem realPairLFactor_dual_denominator_of_pairing {n : ℕ} {es dds ps : List RealBlock}
    (her : realRank es = n) (hdr : realRank dds = n)
    (heirr : IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es))
    (hdirr : IsIrreducibleGKModule (realStandardRep n dds) (realStandardLie n dds))
    (P : Std n es →ₗ[ℂ] Std n dds →ₗ[ℂ] ℂ) (hP : IsRealStandardInvariantPairing n es dds P)
    (hP0 : P ≠ 0) (hps : IsRealLanglandsParameter (realStandardBlock n dds) ps)
    (xs : List RealBlock) :
    (realPairLFactor xs (ps.map RealLocalJacquet.dualBlock)).denominator =
      (realPairLFactor xs es).denominator := by
  obtain ⟨T, hT, hTi⟩ := exists_bijective_of_isRealLanglandsParameter hdr hdirr hps
  let P' : Std n ps →ₗ[ℂ] Std n es →ₗ[ℂ] ℂ := P.flip ∘ₗ T
  have hP' : IsRealStandardInvariantPairing n ps es P' := by
    refine ⟨fun k f g => ?_, fun X f g => ?_⟩
    · change P (realStandardRep n es k g) (T (realStandardRep n ps k f)) = P g (T f)
      rw [hTi.map_realStandardRep]
      exact hP.1 k g (T f)
    · change P g (T (realStandardLie n ps (1 ⊗ₜ X) f)) +
          P (realStandardLie n es (1 ⊗ₜ X) g) (T f) = 0
      rw [hTi.map_realStandardLie, add_comm]
      exact hP.2 X g (T f)
  have hP'0 : P' ≠ 0 := by
    intro h
    apply hP0
    refine LinearMap.ext fun g => LinearMap.ext fun h' => ?_
    obtain ⟨f, rfl⟩ := hT.2 h'
    have := LinearMap.congr_fun (LinearMap.congr_fun h f) g
    simpa [P'] using this
  exact (realStandardPairingPairL n ps es hps.1 her
    (isIrreducibleRealStandardGKModule_of_bijective hdirr hT hTi) heirr P' hP' hP'0 xs).2.symm

/-! ### Normalizing factors of Langlands parameters -/

/-- The real normalizing factors depend on the block parameters only up to permutation of
each list. -/
theorem realNormalizingFactorFunctions_eq_of_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    {ds es : Fin m → List realParameterSystem.Param} (h : ∀ i, (ds i).Perm (es i)) :
    normalizingNumerator realParameterSystem σ ds = normalizingNumerator realParameterSystem σ es ∧
      ∀ a, normalizingDenominator realParameterSystem σ ds a =
        normalizingDenominator realParameterSystem σ es a :=
  ⟨funext fun s => (realNormalizingFactors_eq_of_perm h σ 1 s).1,
    fun a => funext fun s => (realNormalizingFactors_eq_of_perm h σ a s).2⟩

/-- Langlands parameters of irreducible admissible blocks of `GL_N(ℝ)` define the same
normalizing factors. -/
theorem realNormalizingFactors_eq_of_isBlockParameters {N : ℕ} {B : BlockShape N}
    {π : Blocks ℝ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ds es : Fin B.length → List realParameterSystem.Param}
    (hds : IsBlockParameters realParameterSystem π ds)
    (hes : IsBlockParameters realParameterSystem π es) (σ : Equiv.Perm (Fin B.length)) :
    normalizingNumerator realParameterSystem σ ds = normalizingNumerator realParameterSystem σ es ∧
      ∀ a, normalizingDenominator realParameterSystem σ ds a =
        normalizingDenominator realParameterSystem σ es a :=
  realNormalizingFactorFunctions_eq_of_perm σ fun i =>
    perm_of_isRealLanglandsParameter (hπ i) (hds i) (hes i)

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.GeneralLinearResidual

open NumberField
open Langlands.Archimedean Langlands.Automorphic Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean
open Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two real standard blocks of the lists `ds` and `dds`, of ranks `r + 1` and `t + 1`. -/
def realStandardPairBlocks (r t : ℕ) (ds dds : List RealBlock) :
    Blocks ℝ (CuspidalPairEisenstein.blockShape r t) :=
  Fin.cons (realStandardBlock (r + 1) ds) (Fin.cons (realStandardBlock (t + 1) dds) finZeroElim)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}

local notation "RP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}

/-- The two real standard blocks of real place parameters of cuspidal realizations are
irreducible and admissible. -/
theorem realStandardPairBlocks_isIrreducibleAdmissible (T : CuspidalOperatorRealization F r)
    (Td : CuspidalOperatorRealization F t) (v : RP) {ds dds : List RealBlock}
    (hds : T.realization.HasRealPlaceParameter v ds)
    (hdds : Td.realization.HasRealPlaceParameter v dds) :
    ∀ i, (realStandardPairBlocks r t ds dds i).IsIrreducibleAdmissible := by
  have h : ∀ i : Fin 2, (realStandardPairBlocks r t ds dds i).IsIrreducibleAdmissible := by
    intro i
    fin_cases i
    · exact T.isIrreducibleAdmissible_realStandardBlock v hds
    · exact Td.isIrreducibleAdmissible_realStandardBlock v hdds
  exact h

/-- At a real place `v`, let `ds`, `dds`, `es` be place parameters of the cuspidal realizations
`T`, `Td`, `T'`, with `Td` contragredient to `T'`. For the two real standard blocks of `ds` and
`dds` there are Langlands parameters `ps`, a presentation `P₀` of `M(τ, π, ·)` and a
presentation `P` of `N(τ, π, ·)` with these witnesses, for the additive character `ψ_a`; the
pair `L`-factor of `(ps 0, (ps 1)^∨)` has the denominator of the pair `L`-factor of
`(ds, es)`. -/
theorem exists_realBlockSwapNormalizationData (T : CuspidalOperatorRealization F r)
    (T' Td : CuspidalOperatorRealization F t)
    (hTd : Td.realization.IsContragredientOf T'.realization) (v : RP)
    {ds dds es : List RealBlock}
    (hds : T.realization.HasRealPlaceParameter v ds)
    (hdds : Td.realization.HasRealPlaceParameter v dds)
    (hes : T'.realization.HasRealPlaceParameter v es) (a : ℝˣ) :
    ∃ (ps : Fin 2 → List realParameterSystem.Param)
      (P₀ P : MeromorphicFamily (realStandardPairBlocks r t ds dds)
        (permutedBlocks (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
          (realStandardPairBlocks r t ds dds)) id
        (permutedParameter (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)))),
      IsNormalizedPresentationWith realParameterSystem a
          (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
          (realStandardPairBlocks r t ds dds) ps P₀ P ∧
        (realPairLFactor (ps 0) ((ps 1).map RealLocalJacquet.dualBlock)).denominator =
          (realPairLFactor ds es).denominator := by
  have hπ := realStandardPairBlocks_isIrreducibleAdmissible T Td v hds hdds
  obtain ⟨ps, hps⟩ := exists_realBlockParameters hπ
  obtain ⟨P₀, P, hP⟩ :=
    exists_realNormalizedPresentationWith a hπ hps (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
  refine ⟨ps, P₀, P, hP, ?_⟩
  have h0 : IsRealLanglandsParameter (realStandardBlock (r + 1) ds) (ps (0 : Fin 2)) :=
    hps (0 : Fin 2)
  have h1 : IsRealLanglandsParameter (realStandardBlock (t + 1) dds) (ps (1 : Fin 2)) :=
    hps (1 : Fin 2)
  obtain ⟨Q, hQ, hQ0⟩ :=
    RealPlaceContragredient.exists_realStandardInvariantPairing T' Td hTd v es dds hes hdds
  rw [(realPairLFactor_denominator_of_isRealLanglandsParameter hds.1
    (T.isIrreducibleRealStandard v ds hds) h0 _).1]
  exact realPairLFactor_dual_denominator_of_pairing hes.1 hdds.1
    (T'.isIrreducibleRealStandard v es hes) (Td.isIrreducibleRealStandard v dds hdds) Q hQ hQ0
    h1 ds

end Langlands.Global.GeneralLinearResidual
