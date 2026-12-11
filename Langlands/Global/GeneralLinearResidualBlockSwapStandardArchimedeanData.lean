import Langlands.Global.GeneralLinearResidualBlockSwapRealNormalizationData
import Langlands.Global.GeneralLinearResidualBlockSwapComplexNormalizationData
import Langlands.Global.GeneralLinearResidualBlockSwapNormalizingRatios
import Langlands.Global.Factors.CuspidalPairPoleArchimedeanProduct

/-! # The standard archimedean data of the block swap

At the infinite places, the two-block swap of a pair of cuspidal realizations `T`, `T'` is
modelled by the standard blocks of the place parameters of `T` and of the contragredient
realization `dualRealization T'`. This module assembles, at all infinite places at once, the
standard pair blocks, their block models in the place density models, their irreducibility and
admissibility, normalized presentations of the archimedean block-swap operators, and the
identification of the archimedean pair L-factor product of the presentation parameters with
that of the place parameters of `T` and `T'`. See the paired Markdown. -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean
open LocalFactor.Archimedean
open Langlands.Global.GeneralLinearResidual (exists_realBlockSwapNormalizationData
  exists_complexBlockSwapNormalizationData realStandardPairBlocks complexStandardPairBlocks
  realStandardPairBlocks_isIrreducibleAdmissible complexStandardPairBlocks_isIrreducibleAdmissible)
open Langlands.Global.CuspidalPairPoles (archimedeanPairProduct)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- The **standard pair blocks** at the infinite places: at a real place `v` the two real
standard blocks of `bR v` and `bR' v`, at a complex place `v` the two complex standard blocks of
`bC v` and `bC' v`, of sizes `r + 1` and `t + 1`. -/
def standardPairBlocks (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
    (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1) :
    (i : Index F) → Blocks (placeField i) (blockShape r t)
  | .inl v => realStandardPairBlocks r t (bR v) (bR' v)
  | .inr v => complexStandardPairBlocks r t (bC v) (bC' v) (hbC v) (hbC' v)

variable [CompactSpace (AdeleQuotient F)]

/-- **Standard archimedean data of the block swap.** For cuspidal realizations `T`, `T'` and
units `aR`, `aC` at the infinite places there are:

* place parameters `bR v`, `bC v` of `T` and `bR' v`, `bC' v` of `dualRealization T'`, and place
  parameters `esR v`, `esC v` of `T'`;
* block models `e₀ i`, `e₁ i` of the two standard pair blocks in the place density models of `T`
  and `dualRealization T'`;
* the irreducibility and admissibility of the blocks and of the permuted blocks;
* Langlands parameters `dR`, `dC` and normalized presentations `P₀ i`, `P i` of the archimedean
  block-swap operators with these witnesses, for the units `aR`, `aC`;
* the equality of the archimedean pair L-factor product of `(dR · 0, (dR · 1)^∨)`,
  `(dC · 0, (dC · 1)^∨)` with that of the place parameters of `T` and `T'`. -/
theorem exists_standardBlockSwapArchimedeanData (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) (aR : RP → ℝˣ) (aC : CP → ℂˣ) :
    ∃ (bR bR' : RP → List RealBlock) (bC bC' : CP → List ComplexCharacterData)
      (hbC : ∀ v, (bC v).length = r + 1) (hbC' : ∀ v, (bC' v).length = t + 1)
      (esR : RP → List RealBlock) (esC : CP → List ComplexCharacterData)
      (e₀ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)).KFinite ≃ₗ[ℂ]
        T.placeDensityModels.subspace i)
      (e₁ : ∀ i, (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)).KFinite ≃ₗ[ℂ]
        (dualRealization T').placeDensityModels.subspace i)
      (dR : RP → Fin 2 → List RealBlock) (dC : CP → Fin 2 → List ComplexCharacterData)
      (P₀ P : ∀ i, MeromorphicFamily
        (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
        (standardPairBlocks bR bR' bC bC' hbC hbC' i)
        (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks
          (standardPairBlocks bR bR' bC bC' hbC hbC' i)) id
        (NormalizedIntertwining.permutedParameter (B := blockShape r t)
          LocalJacquet.swapBlocks)),
      (∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
        (dualRealization T').realization.HasRealPlaceParameter v (bR' v) ∧
        T'.realization.HasRealPlaceParameter v (esR v)) ∧
      (∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
        (dualRealization T').realization.HasComplexPlaceParameter v (bC' v) ∧
        T'.realization.HasComplexPlaceParameter v (esC v)) ∧
      (∀ i, IsBlockModel T.placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (0 : Fin 2)) (e₀ i)) ∧
      (∀ i, IsBlockModel (dualRealization T').placeDensityModels i
        (standardPairBlocks bR bR' bC bC' hbC hbC' i (1 : Fin 2)) (e₁ i)) ∧
      (∀ i k, (standardPairBlocks bR bR' bC bC' hbC hbC' i k).IsIrreducibleAdmissible) ∧
      (∀ i j, IsAdmissibleGKModule ((permutedBlocks (B := blockShape r t)
        LocalJacquet.swapBlocks (standardPairBlocks bR bR' bC bC' hbC hbC' i)) j).gkRep) ∧
      (∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
        (B := blockShape r t) LocalJacquet.swapBlocks
        (standardPairBlocks bR bR' bC bC' hbC hbC' i) (standardPlaceParams dR dC i)
        (P₀ i) (P i)) ∧
      archimedeanPairProduct (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
          (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) =
        archimedeanPairProduct bR esR bC esC := by
  have hcontra : (dualRealization T').realization.IsContragredientOf T'.realization :=
    (cuspidalContragredientExistence F t T').choose_spec
  -- block models of `T` and of `dualRealization T'`
  choose bR hbR hirrR eR₀ heR₀k heR₀l using fun v : RP => T.exists_realPlaceBlockModel v
  choose bR' hbR' hirrR' eR₁ heR₁k heR₁l using
    fun v : RP => (dualRealization T').exists_realPlaceBlockModel v
  choose bC hbC hirrC eC₀ heC₀k heC₀l using fun v : CP => T.exists_complexPlaceBlockModel v
  choose bC' hbC' hirrC' eC₁ heC₁k heC₁l using
    fun v : CP => (dualRealization T').exists_complexPlaceBlockModel v
  -- place parameters of `T'`
  choose esR hesR using fun v : RP => realCuspidalParameters F t T' v
  choose esC hesC using fun v : CP => exists_cuspidalComplexPlaceParameter T' v
  -- normalized presentations
  choose psR P₀R PR hPR hdenR using fun v : RP =>
    exists_realBlockSwapNormalizationData T T' (dualRealization T') hcontra v (hbR v) (hbR' v)
      (hesR v) (aR v)
  choose psC P₀C PC hPC _ _ hLC _ using fun v : CP =>
    exists_complexBlockSwapNormalizationData T T' (dualRealization T') hcontra v (hbC v)
      (hbC' v) (hesC v) (aC v)
  let hl : ∀ v, (bC v).length = r + 1 := fun v => (hbC v).1
  let hl' : ∀ v, (bC' v).length = t + 1 := fun v => (hbC' v).1
  have hirr : ∀ i k, (standardPairBlocks bR bR' bC bC' hl hl' i k).IsIrreducibleAdmissible := by
    rintro (v | v)
    · exact realStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hbR v)
        (hbR' v)
    · exact complexStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v (hbC v)
        (hbC' v)
  refine ⟨bR, bR', bC, bC', hl, hl', esR, esC,
    fun i => match i with
      | .inl v => eR₀ v
      | .inr v => eC₀ v,
    fun i => match i with
      | .inl v => eR₁ v
      | .inr v => eC₁ v,
    psR, psC,
    fun i => match i with
      | .inl v => P₀R v
      | .inr v => P₀C v,
    fun i => match i with
      | .inl v => PR v
      | .inr v => PC v,
    fun v => ⟨hbR v, hbR' v, hesR v⟩, fun v => ⟨hbC v, hbC' v, hesC v⟩, ?_, ?_, hirr,
    fun i j => (hirr i _).2, ?_, ?_⟩
  · rintro (v | v)
    · exact ⟨fun k f => heR₀k v k f, fun Z f => heR₀l v Z f⟩
    · exact ⟨fun k f => heC₀k v k f, fun Z f => heC₀l v Z f⟩
  · rintro (v | v)
    · exact ⟨fun k f => heR₁k v k f, fun Z f => heR₁l v Z f⟩
    · exact ⟨fun k f => heC₁k v k f, fun Z f => heC₁l v Z f⟩
  · rintro (v | v)
    · exact hPR v
    · exact hPC v
  · funext s
    simp only [archimedeanPairProduct]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      exact congrArg (fun f => (f s)⁻¹) (hdenR v)
    · refine Finset.prod_congr rfl fun v _ => ?_
      exact congrArg (fun L => (L.denominator s)⁻¹) (hLC v)

end Langlands.Global.CuspidalPairEisenstein
