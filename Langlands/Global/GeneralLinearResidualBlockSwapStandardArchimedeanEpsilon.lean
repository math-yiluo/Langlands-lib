import Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanData
import Langlands.Global.RankinSelberg.RealStandardPairEpsilon
import Langlands.Global.Factors.CuspidalPairCompletedEquationTransfer

/-! # Archimedean epsilon factors of the block-swap presentation parameters

The archimedean pair epsilon factors of the Langlands parameters of the standard pair blocks
of the block swap equal those of the place parameters of the two cuspidal realizations. See
the paired Markdown.
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.Automorphic Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Std" => realStandardKFinite

/-- For an irreducible real standard module of `ds`, a Langlands parameter `es` of its block
has the real pair epsilon factors of `ds` against every list of real blocks, in either
slot. -/
theorem realPairEpsilon_of_isRealLanglandsParameter {n : ℕ} {ds es : List RealBlock}
    (hr : realRank ds = n)
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    (he : IsRealLanglandsParameter (realStandardBlock n ds) es) (xs : List RealBlock)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon es xs a c hc s = realPairEpsilon ds xs a c hc s ∧
      realPairEpsilon xs es a c hc s = realPairEpsilon xs ds a c hc s := by
  obtain ⟨T, hT, hTi⟩ := exists_bijective_of_isRealLanglandsParameter hr hirr he
  have hT0 : T ≠ 0 := by
    let : Nontrivial (Std n ds) := hirr.1
    intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : Std n ds)
    obtain ⟨g, rfl⟩ := hT.2 f
    exact hf (by rw [h, LinearMap.zero_apply])
  exact realStandardIntertwinerPairEpsilon he.1 hr
    (isIrreducibleRealStandardGKModule_of_bijective hirr hT hTi) hirr T hTi hT0 xs a c hc s

/-- Let the real standard modules of `es` and `dds` be irreducible and carry a nonzero
invariant pairing. For a Langlands parameter `ps` of the block of `dds`, the real pair epsilon
factors of `xs` against `ps.map dualBlock` and against `es` are equal. -/
theorem realPairEpsilon_dual_of_pairing {n : ℕ} {es dds ps : List RealBlock}
    (her : realRank es = n) (hdr : realRank dds = n)
    (heirr : IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es))
    (hdirr : IsIrreducibleGKModule (realStandardRep n dds) (realStandardLie n dds))
    (P : Std n es →ₗ[ℂ] Std n dds →ₗ[ℂ] ℂ) (hP : IsRealStandardInvariantPairing n es dds P)
    (hP0 : P ≠ 0) (hps : IsRealLanglandsParameter (realStandardBlock n dds) ps)
    (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon xs (ps.map RealLocalJacquet.dualBlock) a c hc s =
      realPairEpsilon xs es a c hc s := by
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
  exact (realStandardPairingPairEpsilon hps.1 her
    (isIrreducibleRealStandardGKModule_of_bijective hdirr hT hTi) heirr P' hP' hP'0
    xs a c hc s).2.symm

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.GeneralLinearResidual

open NumberField
open Langlands.Archimedean Langlands.Automorphic Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean
open Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- At a real place `v`, let `ds`, `dds`, `es` be place parameters of the cuspidal realizations
`T`, `Td`, `T'`, with `Td` contragredient to `T'`. For Langlands parameters `ps` of the two real
standard blocks of `ds` and `dds`, the real pair epsilon factor of `(ps 0, (ps 1)^∨)` equals
that of `(ds, es)`. -/
theorem realBlockSwapPairEpsilon_eq (T : CuspidalOperatorRealization F r)
    (T' Td : CuspidalOperatorRealization F t)
    (hTd : Td.realization.IsContragredientOf T'.realization)
    (v : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v})
    {ds dds es : List RealBlock}
    (hds : T.realization.HasRealPlaceParameter v ds)
    (hdds : Td.realization.HasRealPlaceParameter v dds)
    (hes : T'.realization.HasRealPlaceParameter v es)
    {ps : Fin 2 → List realParameterSystem.Param}
    (hps : IsBlockParameters realParameterSystem (realStandardPairBlocks r t ds dds) ps)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon (ps 0) ((ps 1).map RealLocalJacquet.dualBlock) a c hc s =
      realPairEpsilon ds es a c hc s := by
  have h0 : IsRealLanglandsParameter (realStandardBlock (r + 1) ds) (ps (0 : Fin 2)) :=
    hps (0 : Fin 2)
  have h1 : IsRealLanglandsParameter (realStandardBlock (t + 1) dds) (ps (1 : Fin 2)) :=
    hps (1 : Fin 2)
  obtain ⟨Q, hQ, hQ0⟩ :=
    RealPlaceContragredient.exists_realStandardInvariantPairing T' Td hTd v es dds hes hdds
  rw [(realPairEpsilon_of_isRealLanglandsParameter hds.1
    (T.isIrreducibleRealStandard v ds hds) h0 _ a c hc s).1]
  exact realPairEpsilon_dual_of_pairing hes.1 hdds.1
    (T'.isIrreducibleRealStandard v es hes) (Td.isIrreducibleRealStandard v dds hdds) Q hQ hQ0
    h1 ds a c hc s

/-- At a complex place `v`, let `ds`, `dds`, `es` be place parameters of the cuspidal
realizations `T`, `Td`, `T'`, with `Td` contragredient to `T'`. For Langlands parameters `ps`
of the two complex standard blocks of `ds` and `dds`, the complex pair epsilon factor of
`(ps 0, (ps 1)^∨)` equals that of `(ds, es)`. -/
theorem complexBlockSwapPairEpsilon_eq (T : CuspidalOperatorRealization F r)
    (T' Td : CuspidalOperatorRealization F t)
    (hTd : Td.realization.IsContragredientOf T'.realization)
    (v : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v})
    {ds dds es : List ComplexCharacterData}
    (hds : T.realization.HasComplexPlaceParameter v ds)
    (hdds : Td.realization.HasComplexPlaceParameter v dds)
    (hes : T'.realization.HasComplexPlaceParameter v es)
    {ps : Fin 2 → List complexParameterSystem.Param}
    (hps : IsBlockParameters complexParameterSystem
      (complexStandardPairBlocks r t ds dds hds.1 hdds.1) ps)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    complexPairEpsilon (ps 0) ((ps 1).map ComplexCharacterData.inverse) a c hc s =
      complexPairEpsilon ds es a c hc s := by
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
  exact complexPairEpsilon_perm h0 h1' a c hc s

end Langlands.Global.GeneralLinearResidual

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean
open LocalFactor.Archimedean
open Langlands.Global.GeneralLinearResidual (realBlockSwapPairEpsilon_eq
  complexBlockSwapPairEpsilon_eq)
open Langlands.Global.CuspidalPairPoles (archimedeanPairEpsilonProduct completedPairEpsilonProduct)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}

local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- The archimedean pair epsilon product of two-block parameters `dR`, `dC` at the infinite
places: at a real place `v` the real pair epsilon factor of `(dR v 0, (dR v 1)^∨)`, at a complex
place the complex pair epsilon factor of `(dC v 0, (dC v 1)^∨)`, for the units `aR`, `aC` and the
self-dual scales. -/
def blockSwapArchimedeanEpsilon (dR : RP → Fin 2 → List RealBlock)
    (dC : CP → Fin 2 → List ComplexCharacterData) (aR : RP → ℝˣ) (aC : CP → ℂˣ) : ℂ → ℂ :=
  archimedeanPairEpsilonProduct (fun v => dR v 0)
    (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
    (fun v => (dC v 1).map complexParameterSystem.dual) aR aC

/-- **Archimedean epsilon factors of the presentation parameters.** Let `bR`, `bC` be place
parameters of `T`, `bR'`, `bC'` of `dualRealization T'` and `esR`, `esC` of `T'`, and let `dR`,
`dC` be Langlands parameters of the standard pair blocks of `bR`, `bR'`, `bC`, `bC'`. Then the
archimedean pair epsilon product of `(dR · 0, (dR · 1)^∨)`, `(dC · 0, (dC · 1)^∨)` equals that
of `(bR, esR)`, `(bC, esC)`. -/
theorem blockSwapArchimedeanEpsilon_eq (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t)
    {bR bR' : RP → List RealBlock} {bC bC' : CP → List ComplexCharacterData}
    {hbC : ∀ v, (bC v).length = r + 1} {hbC' : ∀ v, (bC' v).length = t + 1}
    {esR : RP → List RealBlock} {esC : CP → List ComplexCharacterData}
    {dR : RP → Fin 2 → List RealBlock} {dC : CP → Fin 2 → List ComplexCharacterData}
    (hparR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
      T'.realization.HasRealPlaceParameter v (esR v))
    (hparC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
      T'.realization.HasComplexPlaceParameter v (esC v))
    (hps : ∀ i, IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ) :
    blockSwapArchimedeanEpsilon dR dC aR aC = archimedeanPairEpsilonProduct bR esR bC esC aR aC := by
  have hcontra : (dualRealization T').realization.IsContragredientOf T'.realization :=
    (cuspidalContragredientExistence F t T').choose_spec
  funext s
  unfold blockSwapArchimedeanEpsilon archimedeanPairEpsilonProduct
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg Units.val (realBlockSwapPairEpsilon_eq T T' (dualRealization T') hcontra v
      (hparR v).1 (hparR v).2.1 (hparR v).2.2 (hps (.inl v)) _ _ _ s)
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg Units.val (complexBlockSwapPairEpsilon_eq T T' (dualRealization T') hcontra v
      (hparC v).1 (hparC v).2.1 (hparC v).2.2 (hps (.inr v)) _ _ _ s)

open Langlands.Global.CuspidalPairFunctionalEquation in
/-- Under the hypotheses of `blockSwapArchimedeanEpsilon_eq`, the completed epsilon product of
any finite factor choice `e` and exceptional set `S` with the presentation parameters
`(dR · 0, (dR · 1)^∨)`, `(dC · 0, (dC · 1)^∨)` equals that with the place parameters
`(bR, esR)`, `(bC, esC)`. -/
theorem completedPairEpsilonProduct_blockSwap_eq (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t)
    {bR bR' : RP → List RealBlock} {bC bC' : CP → List ComplexCharacterData}
    {hbC : ∀ v, (bC v).length = r + 1} {hbC' : ∀ v, (bC' v).length = t + 1}
    {esR : RP → List RealBlock} {esC : CP → List ComplexCharacterData}
    {dR : RP → Fin 2 → List RealBlock} {dC : CP → Fin 2 → List ComplexCharacterData}
    (hparR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
      T'.realization.HasRealPlaceParameter v (esR v))
    (hparC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
      T'.realization.HasComplexPlaceParameter v (esC v))
    (hps : ∀ i, IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i))
    {r₁ t₁ : ℕ} {T₁ Td₁ : CuspidalOperatorRealization F r₁}
    {T₁' Td₁' : CuspidalOperatorRealization F t₁}
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {P : CuspidalSpectralPresentation.{u, u} T₁} {P' : CuspidalSpectralPresentation.{u, u} T₁'}
    {Pd : CuspidalSpectralPresentation.{u, u} Td₁}
    {Pd' : CuspidalSpectralPresentation.{u, u} Td₁'}
    {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
    {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ) :
    completedPairEpsilonProduct e S (fun v => dR v 0)
        (fun v => (dR v 1).map realParameterSystem.dual) (fun v => dC v 0)
        (fun v => (dC v 1).map complexParameterSystem.dual) aR aC =
      completedPairEpsilonProduct e S bR esR bC esC aR aC := by
  have h := blockSwapArchimedeanEpsilon_eq T T' hparR hparC hps aR aC
  unfold blockSwapArchimedeanEpsilon at h
  funext s
  simp only [completedPairEpsilonProduct, h]

end Langlands.Global.CuspidalPairEisenstein
