import Langlands.Global.GeneralLinearResidualBlockSwapNormalizedFactorization
import Langlands.Representation.NormalizedIntertwining.ShahidiNormalizedEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointTransportEntireCoefficients

/-! # Holomorphy of the normalized block-swap sum

In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1 and the proof of Lemma III.1), the normalized
local operators are holomorphic on flat families. This module proves that, for normalized
presentations at the finite places of `S` and at the infinite places, the flat normalized sum
`blockSwapFlatNormalizedSum` of the normalized local values `finiteBlockSwapNormalizedValues` and
operators `archimedeanBlockSwapNormalizedOperators` is an entire function of `s`.

* `padicNormalizedValue_isEntireCombination_of_flat` and
  `padicNormalizedValue_flatShift_isEntireCombination`: at a finite place, the normalized values on
  flat families are finite combinations of fixed vectors with entire coefficients.
* `hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators`: at the infinite places,
  the normalized operators applied to flat transports have holomorphic compact pictures.
* `differentiable_blockSwapFlatNormalizedSum`: the flat normalized sum is entire.
-/

noncomputable section

universe u

open scoped TensorProduct Classical ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation

open private semilocalIntegral_of_kernel padicAdmissible shahidi_convergence_addHaar modulusScaling
  padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
open private component_openCellWeyl from
  Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanBridge

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData

private local instance : MeasurableSpace MatInf := borel _
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
  (D : CuspidalSpectralPresentation.{u, u} T)
  (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)


open CompletionPadic (padicField)

set_option quotPrecheck false in
local notation "canonRep" v:max k:max P:max h:max =>
  @CategoryTheory.ObjectProperty.FullSubcategory.mk _ _
    (@smoothRepProperty ℂ (Langlands.GeneralLinear k (padicField v).Carrier) _ _
      ((padicField v).canonicalTopologicalData.generalLinearTopology k)) P h

set_option quotPrecheck false in
local notation "twoBlocks" v:max =>
  Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
    (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
    (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))

set_option quotPrecheck false in
local notation "FinFamily" v:max =>
  (letI := (padicField v).canonicalTopologicalData.topology;
    Langlands.NormalizedIntertwining.RationalFamily (twoBlocks v)
      (Langlands.NormalizedIntertwining.permutedBlocks
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) (twoBlocks v))
      id (Langlands.NormalizedIntertwining.permutedParameter
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))))

/-! ### The finite places -/

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- **Normalized values on flat families.** Let `P₀`, `P₁` be smooth representations of
`GL_{r+1}` and `GL_{t+1}` at a finite place `v`, read for the canonical topology of
`padicField v`, whose two blocks have central characters `ω i`, and let `Q₀`, `Q` present the
unnormalized and normalized operators of the interchange of the two blocks, certified by
`IsNormalizedPresentationWith` for the self-dual Haar measure `ν` of `ψv`, the polynomials `L` and
the `ε`-data `e`. For a flat family `f z` of Shahidi source vectors and every point `y`, the values
`padicNormalizedValue v P₀ P₁ h₀ h₁ Q z y (f z)` form an entire combination. -/
theorem padicNormalizedValue_isEntireCombination_of_flat (v : FinitePlace F)
    (P₀ : Rep.{u} ℂ (FiniteLocalGL F (r + 1) v)) (P₁ : Rep.{u} ℂ (FiniteLocalGL F (t + 1) v))
    (h₀ : @IsSmooth ℂ (FiniteLocalGL F (r + 1) v) P₀.V _ _ _ _
      ((padicData v).generalLinearTopology (r + 1)) P₀.ρ)
    (h₁ : @IsSmooth ℂ (FiniteLocalGL F (t + 1) v) P₁.V _ _ _ _
      ((padicData v).generalLinearTopology (t + 1)) P₁.ρ)
    (ψv : letI := (padicData v).topology; UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicData v) ψv)
    (ω : Fin 2 → ((padicField v).Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → Polynomial ℂ) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        (Langlands.NormalizedIntertwining.permutedBlocks (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀)
            (canonRep v (t + 1) P₁ h₁)))
        id (Langlands.NormalizedIntertwining.permutedParameter (Equiv.swap (0 : Fin 2) 1)))
    (hω : letI := (padicData v).topology
      ∀ i, Classification.HasScalarCharacter
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁)
          i).representation GeneralLinear.scalar (ω i))
    (hQ : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v) ψv ν
        (Equiv.swap (0 : Fin 2) 1)
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        L e Q₀ Q)
    (f : ∀ z : ℂ, (padicData v).ShahidiSourceSpace hm hn z P₀.ρ P₁.ρ)
    (hf : Langlands.NormalizedIntertwining.IsFlatShahidiSourceFamily
      (F := CompletionPadic.padicField v) r t P₀.ρ P₁.ρ f)
    (y : FiniteLocalGL F Nv v) :
    IsEntireCombination fun z => padicNormalizedValue v P₀ P₁ h₀ h₁ Q z y (f z) := by
  have hex := Langlands.NormalizedIntertwining.balancedNormalizedValue_flat
    (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁) ψv ν ω L e Q₀ Q hω hQ.1 hQ.2.1 hQ.2.2
  obtain ⟨-, hflat⟩ := hex
  have hz := hflat f hf y
  obtain ⟨d, w, h, hh, hz⟩ := hz
  exact ⟨d, h, w, hh, hz⟩

set_option maxHeartbeats 1000000 in
/-- **Normalized values on flat shifts.** At a finite place `v` where the local components of `D`
and `Dd` are irreducible and admissible, let `Q₀`, `Q` present the unnormalized and normalized
operators of the interchange of the two blocks of the local factors, certified by
`IsNormalizedPresentationWith`. For every source vector `f₀` at `0` and every point `y`, the
normalized values `padicNormalizedValue v … Q z y` of the flat shifts
`padicFlatShift D Dd v 0 z f₀` form an entire combination. -/
theorem padicNormalizedValue_flatShift_isEntireCombination (v : FinitePlace F)
    (hI₀ : (D.localComponent v).IsIrreducible) (hA₀ : (D.localComponent v).IsAdmissible)
    (hI₁ : (Dd.localComponent v).IsIrreducible) (hA₁ : (Dd.localComponent v).IsAdmissible)
    (ψv : letI := (padicData v).topology; UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicData v) ψv)
    (L : Fin 2 → Fin 2 → Polynomial ℂ) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : FinFamily v)
    (hQ : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v) ψv ν
        (Equiv.swap (0 : Fin 2) 1) (twoBlocks v) L e Q₀ Q)
    (y : FiniteLocalGL F Nv v)
    (f₀ : (padicData v).ShahidiSourceSpace hm hn 0 (π₁ v) (π₂ v)) :
    IsEntireCombination fun z => padicNormalizedValue v (D.localFactor v).obj
      (Dd.localFactor v).obj (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v))
      Q z y (padicFlatShift D Dd v 0 z f₀) := by
  let := (padicData v).topology
  obtain ⟨ω₀, hω₀⟩ := exists_hasScalarCharacter_canonRep D v hI₀ hA₀
  obtain ⟨ω₁, hω₁⟩ := exists_hasScalarCharacter_canonRep Dd v hI₁ hA₁
  have hω : ∀ i : Fin 2, Classification.HasScalarCharacter ((twoBlocks v) i).representation
      GeneralLinear.scalar (![ω₀, ω₁] i) := by
    intro i
    fin_cases i
    · exact hω₀
    · exact hω₁
  exact padicNormalizedValue_isEntireCombination_of_flat v (D.localFactor v).obj
    (Dd.localFactor v).obj (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v))
    ψv ν ![ω₀, ω₁] L e Q₀ Q hω hQ (fun z => padicFlatShift D Dd v 0 z f₀)
    (isFlatShahidiSourceFamily_padicFlatShift D Dd v f₀) y

/-! ### The infinite places -/

omit [CompactSpace (AdeleQuotient F)] in
/-- Each coordinate of the parameter `placeParameter r t s` is a constant multiple of `s`. -/
theorem placeParameter_apply_eq_mul (s : ℂ) (j : Fin (blockShape r t).length) :
    placeParameter r t s j = placeParameter r t 1 j * s := by
  have hj : ∀ j : Fin 2, placeParameter r t s j = placeParameter r t 1 j * s := by
    intro j
    fin_cases j <;> simp [placeParameter] <;> ring
  exact hj j

omit [CompactSpace (AdeleQuotient F)] in
/-- The parameter `placeParameter r t s` depends holomorphically on `s`. -/
theorem differentiable_placeParameter : Differentiable ℂ (placeParameter r t) := by
  rw [differentiable_pi]
  intro j
  have hfun : (fun s => placeParameter r t s j) = fun s => placeParameter r t 1 j * s :=
    funext fun s => placeParameter_apply_eq_mul s j
  rw [hfun]
  exact (differentiable_const _).mul differentiable_id

omit [CompactSpace (AdeleQuotient F)] in
/-- Translating by the sign block scalar `swapSigns` does not change the compact picture of a flat
transport: the compact picture of the translate of the flat transport of `f` from
`placeParameter r t 0` to `placeParameter r t s` is that of the translate of `f`. -/
theorem compactRestriction_blockScalarTranslation_flatTransport (i : Index F) (s : ℂ)
    (f : inducedKFinite (π i) (placeParameter r t 0)) :
    compactRestriction (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t)
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) f)) =
    compactRestriction (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t) f) := by
  rw [blockScalarTranslation_apply, blockScalarTranslation_apply]
  exact compactRestriction_translateByBlockScalar_congr _ (norm_swapSigns (placeField i))
    (compactRestriction_flatTransport _ _ _ _ _)

omit [CompactSpace (AdeleQuotient F)] in
/-- The normalized archimedean operator at `i` is the numerator of `P i` at `placeParameter r t s`
applied after translation by the sign block scalar `swapSigns`. -/
theorem archimedeanBlockSwapNormalizedOperators_apply
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (i : Index F) (s : ℂ) (x : inducedKFinite (π i) (placeParameter r t s)) :
    archimedeanBlockSwapNormalizedOperators P i s x =
      ((P i).num (placeParameter r t s)).val
        (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t) x) := by
  simp only [archimedeanBlockSwapNormalizedOperators, openCellNumerator, LinearMap.comp_apply]
  rfl

omit [CompactSpace (AdeleQuotient F)] in
/-- Let `P i` be meromorphic families of normalized operators for the interchange of the two
blocks of `π i` whose target blocks are admissible. For `K`-finite vectors `f i` at the parameter
`placeParameter r t 0`, the numerators of `P i` at `placeParameter r t s`, applied to the sign
translates of the flat transports of `f i` to `placeParameter r t s`, have holomorphic compact
pictures. -/
theorem hasHolomorphicCompactPictures_num_blockScalarTranslation_flatTransport
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (f : ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    HasHolomorphicCompactPictures
      (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
        LocalJacquet.swapBlocks (placeParameter r t s))
      (fun s i => ((P i).num (placeParameter r t s)).val
        (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t)
          (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f i)))) := by
  have h := hasHolomorphicCompactPictures_num_flat P hadm (placeParameter r t)
    differentiable_placeParameter
    (fun s i => blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t)
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) (f i)))
    (fun i => compactRestriction
      (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t) (f i)))
  have hf := fun s i => compactRestriction_blockScalarTranslation_flatTransport (π := π) i s (f i)
  exact h hf

omit [CompactSpace (AdeleQuotient F)] in
/-- **Normalized archimedean operators on flat families.** Let `P i` be meromorphic families of
normalized operators for the interchange of the two blocks of `π i` whose target blocks are
admissible. For `K`-finite vectors `f i` at the parameter `placeParameter r t 0`, the vectors
`archimedeanBlockSwapNormalizedOperators P i s` of the flat transports of `f i` to
`placeParameter r t s` have holomorphic compact pictures. -/
theorem hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (f : ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    HasHolomorphicCompactPictures
      (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
        LocalJacquet.swapBlocks (placeParameter r t s))
      (fun s i => archimedeanBlockSwapNormalizedOperators P i s
        (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
          (placeParameter r t 0) (placeParameter r t s) (f i))) := by
  have heq : (fun s i => archimedeanBlockSwapNormalizedOperators P i s
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) (f i))) =
      fun s i => ((P i).num (placeParameter r t s)).val
        (blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t)
          (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f i))) := by
    funext s i
    exact archimedeanBlockSwapNormalizedOperators_apply P i s _
  rw [heq]
  exact hasHolomorphicCompactPictures_num_blockScalarTranslation_flatTransport P hadm f

/-! ### The normalized sum -/

omit [CompactSpace (AdeleQuotient F)] in
/-- The rational families `Q₀ v` and `Q v`, at the places `v ∈ S`, present the unnormalized and
the normalized operators of the interchange of the two blocks of the local factors of `D` and `Dd`
at `v` (read for the canonical topology of `padicField v`), for the unitary additive characters
`ψv v`, their self-dual Haar measures `ν v`, the polynomials `L v` and the `ε`-data `ε v`:
each pair satisfies `IsNormalizedPresentationWith`. -/
def IsFiniteBlockSwapNormalizedPresentation (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (L : S → Fin 2 → Fin 2 → Polynomial ℂ) (ε : S → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : ∀ v : S, FinFamily v.1) : Prop :=
  ∀ v : S, letI := (padicData v.1).topology
    Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
      (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (L v) (ε v) (Q₀ v) (Q v)

set_option maxHeartbeats 2000000 in
/-- **Holomorphy of the flat normalized sum.** Let `Q v` be rational families of normalized
operators at the places `v` of `S`, presented with `Q₀ v` as in
`IsFiniteBlockSwapNormalizedPresentation`, where the local components of `D` and `Dd` at `v` are
irreducible and admissible, and let `P i` be
meromorphic families of normalized operators at the infinite places with admissible target
blocks. Then for all flat data `Λ`, `f_fin`, `f_inf` and every `g`, the flat normalized sum
`blockSwapFlatNormalizedSum` of `finiteBlockSwapNormalizedValues D Dd S Q` and
`archimedeanBlockSwapNormalizedOperators P` is an entire function of `s`. -/
theorem differentiable_blockSwapFlatNormalizedSum (S : Finset (FinitePlace F))
    (hI₀ : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA₀ : ∀ v : S, (D.localComponent v.1).IsAdmissible)
    (hI₁ : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA₁ : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (L : S → Fin 2 → Fin 2 → Polynomial ℂ) (ε : S → Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : ∀ v : S, FinFamily v.1)
    (hQ : IsFiniteBlockSwapNormalizedPresentation D Dd S ψv ν L ε Q₀ Q)
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hadm : ∀ i j, IsAdmissibleGKModule
      ((permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) j).gkRep)
    (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    Differentiable ℂ fun s => blockSwapFlatNormalizedSum e₀ e₁ D Dd S
      (finiteBlockSwapNormalizedValues D Dd S Q) (archimedeanBlockSwapNormalizedOperators P)
      s g Λ f_fin f_inf := by
  have hY : ∀ (j : Fin d) (v : S), IsEntireCombination fun s =>
      finiteBlockSwapNormalizedValues D Dd S Q v s (padicBlockSwapPoint v.1 0 g)
        (padicFlatShift D Dd v.1 0 s (f_fin j v)) := by
    intro j v
    have h := padicNormalizedValue_flatShift_isEntireCombination D Dd v.1 (hI₀ v) (hA₀ v)
      (hI₁ v) (hA₁ v) (ψv v) (ν v) (L v) (ε v) (Q₀ v) (Q v) (hQ v)
      (padicBlockSwapPoint v.1 0 g) (f_fin j v)
    exact h.map pairFlip.symm.toLinearMap
  have hZ : ∀ j : Fin d, HasHolomorphicCompactPictures
      (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
        LocalJacquet.swapBlocks (placeParameter r t s))
      (fun s i => archimedeanBlockSwapNormalizedOperators P i s
        (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
          (placeParameter r t 0) (placeParameter r t s) (f_inf j i))) := fun j =>
    hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators P hadm (f_inf j)
  have hs : ∀ (i : Index F) (k : Fin (NormalizedIntertwining.permutedShape (blockShape r t)
      LocalJacquet.swapBlocks).length), Differentiable ℂ fun s =>
      NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
        (placeParameter r t s) k := fun _ k =>
    differentiable_pi.1 differentiable_placeParameter _
  have h := differentiable_sum_jointTransport_of_isEntireCombination
    (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks (cuspidalJointRealization e₀ e₁))
    (fun s (_ : Index F) => NormalizedIntertwining.permutedParameter (B := blockShape r t)
      LocalJacquet.swapBlocks (placeParameter r t s)) hs Λ
    (fun j v s => finiteBlockSwapNormalizedValues D Dd S Q v s (padicBlockSwapPoint v.1 0 g)
      (padicFlatShift D Dd v.1 0 s (f_fin j v))) hY
    (fun j s i => archimedeanBlockSwapNormalizedOperators P i s
      (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
        (placeParameter r t 0) (placeParameter r t s) (f_inf j i))) hZ
    (fun i => (placeModel i).component g)
  exact h

end Langlands.Global.CuspidalPairEisenstein
