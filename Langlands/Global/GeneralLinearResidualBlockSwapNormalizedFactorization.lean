import Langlands.Global.GeneralLinearResidualBlockSwapFlatClearedFactorization
import Langlands.Global.GeneralLinearResidualBlockSwapFiniteNormalizationAssembly
import Langlands.Representation.NormalizedIntertwining.Archimedean.RegularNormalizedPresentation

/-! # The normalized factorization of the archimedean block-swap integral

This file instantiates the s-uniform cleared factorization
`blockSwapArchimedeanIntegral_flat_cleared` with the normalizations of the local intertwining
operators of the interchange of the two blocks, as in the normalization of the global intertwining
operator in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989) (the local
normalization is defined in §I.1, p. 607, and used in the proof of Lemma III.1).

* At the places `v` of `S`, `exists_localFactor_blockSwap_normalizedValue` gives normalized
  presentations `Q v` for the pair `L`- and `ε`-factors of a finite pair factor choice `e`, for the
  Haar measures `μS v` obtained from the self-dual measures `e.measure v`
  (`exists_completion_haar_heq`).
* At the infinite places `i`, `exists_archimedean_blockSwap_regular_cleared` collects the regular
  normalized presentations `P i` of `exists_openCellIntertwining_eq_num_regular` on a common half
  plane `Re s > c`.

The theorem `blockSwapArchimedeanIntegral_normalized` then writes the product of all normalizing
denominators times the archimedean block-swap integral as the explicit scalars times the product of
all normalizing numerators times `blockSwapFlatNormalizedSum` of the normalized values and
operators, together with the certificates of the presentations and the regularity of their
denominators on the half-plane. -/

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


/-! ### The factorization -/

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

/-! ### The archimedean places -/

section Archimedean

/-- The archimedean normalizing numerator of the interchange of the two blocks at the indexed
infinite place `i`, for the parameter system `Sys i` and the parameters `ds i`, at
`placeParameter r t s`. -/
def archimedeanBlockSwapNormalizingNumerator (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param) (i : Index F) (s : ℂ) : ℂ :=
  normalizingNumerator (Sys i) LocalJacquet.swapBlocks (ds i) (placeParameter r t s)

/-- The archimedean normalizing denominator of the interchange of the two blocks at the indexed
infinite place `i`, for the parameter system `Sys i`, the parameters `ds i` and the unit `a i` of
the additive character, at `placeParameter r t s`. -/
def archimedeanBlockSwapNormalizingDenominator
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param)
    (a : ∀ i : Index F, (placeField i)ˣ)
    (i : Index F) (s : ℂ) : ℂ :=
  normalizingDenominator (Sys i) LocalJacquet.swapBlocks (ds i) (a i) (placeParameter r t s)

/-- A real bound beyond every member of a finite family of reals. -/
theorem BlockSwapCleared.lt_of_sum_abs_lt {ι : Type*} [Fintype ι] (c : ι → ℝ) (i : ι) {x : ℝ}
    (hx : ∑ j, |c j| < x) : c i < x :=
  lt_of_le_of_lt ((le_abs_self (c i)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i))) hx

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- **The archimedean cleared identities on a common right half-plane.** At every indexed infinite
place `i`, let `P₀ i`, `P' i` be presentations of the unnormalized and normalized operators of the
interchange of the two blocks of `π i`, for a parameter system `Sys i` with entire `ε`-factors and
pair `L`-factors regular on right half-planes. Then there are normalized presentations `P i` with
the same certificates, positive constants `κ i` comparing `μ i` with the self-dual measures, and
`c` such that for `Re s > c`, at every `i`, `P i` is regular at `placeParameter r t s` and for
every intertwining integral `A` for `μ i` at `placeParameter r t s`, the normalizing denominator
times `(P i).den` times the open-cell form of `A` is `κ i ^ #inversions` times the normalizing
numerator times the numerator of `P i`. -/
theorem exists_archimedean_blockSwap_regular_cleared
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (hε : ∀ i a xs ys, Differentiable ℂ (fun z => ((Sys i).pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ i xs ys (z : ℂ),
      (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + (Sys i).exponentRe x + (Sys i).exponentRe y) →
        ((Sys i).pairL xs ys).denominator z ≠ 0)
    (a : ∀ i : Index F, (placeField i)ˣ)
    {ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param}
    {P₀ P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)}
    (h : ∀ i, IsNormalizedPresentationWith (Sys i) (a i) (B := blockShape r t)
      LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P' i))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    ∃ (P : ∀ i, MeromorphicFamily
        (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
        (π i) (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
      (c : ℝ) (κ : Index F → ℝ≥0),
      (∀ i, IsNormalizedPresentationWith (Sys i) (a i) (B := blockShape r t)
          LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P i) ∧
        0 < κ i ∧ (μ i).measure = κ i • ((Sys i).selfDualMeasure (a i)).measure) ∧
      ∀ s : ℂ, c < s.re → ∀ i,
        (P i).IsRegularAt (placeParameter r t s) ∧
        ∀ A : InducedMap (B := blockShape r t)
            (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (π i) (placeParameter r t s)
            (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
            (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
              (placeParameter r t s)),
          IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
            LocalJacquet.swapBlocks (π i) (placeParameter r t s) A →
          ∀ f : inducedKFinite (π i) (placeParameter r t s),
            (archimedeanBlockSwapNormalizingDenominator Sys ds a i s *
                (P i).den (placeParameter r t s)) • openCellIntertwining A f =
              ((((κ i : ℝ) : ℂ) ^ Fintype.card
                  (NormalizedIntertwining.InversionCoordinates (blockShape r t) LocalJacquet.swapBlocks)) *
                archimedeanBlockSwapNormalizingNumerator Sys ds i s) •
                openCellNumerator (P i) (placeParameter r t s) f := by
  have hex := fun i => exists_openCellIntertwining_eq_num_regular (Sys i) (hε i) (hL i) (a i)
    (h i) (μ i)
  choose P c₀ κ hP using hex
  refine ⟨P, ∑ i, |c₀ i|, κ, fun i => ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1⟩, fun s hs i => ?_⟩
  have hsub : c₀ i < (placeParameter r t s (0 : Fin 2) - placeParameter r t s (1 : Fin 2)).re := by
    rw [placeParameter_sub]
    exact BlockSwapCleared.lt_of_sum_abs_lt c₀ i hs
  exact (hP i).2.2.2 (placeParameter r t s) hsub

/-- The **archimedean normalized operators**: for meromorphic families `P i` of normalized
operators of the interchange of the two blocks of `π i`, the numerator of `P i` at
`placeParameter r t s`, applied to `K`-finite vectors. -/
def archimedeanBlockSwapNormalizedOperators
    (P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (i : Index F) (s : ℂ) :
    inducedKFinite (π i) (placeParameter r t s) →
      inducedKFinite (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
          (placeParameter r t s)) :=
  fun f => openCellNumerator (P i) (placeParameter r t s) f

end Archimedean

open CompletionPadic (padicField)

/-! ### Haar measures on the local matrices -/

omit [CompactSpace (AdeleQuotient F)] in
/-- Transport of an additive Haar measure along equal topologies and measurable structures. -/
theorem BlockSwapCleared.exists_heq_isAddHaarMeasure {X : Type*} [AddGroup X]
    (t₁ t₂ : TopologicalSpace X) (m₁ m₂ : MeasurableSpace X) (htop : t₁ = t₂) (hmeas : m₁ = m₂)
    (μ : @Measure X m₁) (hμ : @Measure.IsAddHaarMeasure X _ t₁ m₁ μ) :
    ∃ μ' : @Measure X m₂, @Measure.IsAddHaarMeasure X _ t₂ m₂ μ' ∧ HEq μ' μ := by
  subst htop
  subst hmeas
  exact ⟨μ, hμ, HEq.rfl⟩

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- A Haar measure for the canonical topology of `padicField v` on the `j × k` matrices, read as
an additive Haar measure for the topology of the completion `FiniteCompletion F v`: the
rectangular measure of an additive Haar measure `ν` of the canonical topology. -/
theorem exists_completion_haar_heq (v : FinitePlace F) (j k : ℕ)
    (ν : @HarmonicAnalysis.AdditiveHaarMeasure (padicField v).Carrier _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology)) :
    ∃ μ : Measure (Matrix (Fin j) (Fin k) (FiniteCompletion F v)), μ.IsAddHaarMeasure ∧
      HEq μ (@RankinSelberg.rectangularMeasure _ _ (padicField v).canonicalTopologicalData.topology
        (@borel _ (padicField v).canonicalTopologicalData.topology) ν j k) := by
  have ht : (padicField v).canonicalTopologicalData.topology =
      (inferInstanceAs (TopologicalSpace (v.adicCompletion F))) :=
    (CompletionPadic.completion_topology_eq v).symm
  have hHaar : @Measure.IsAddHaarMeasure (Matrix (Fin j) (Fin k) (padicField v).Carrier) _
      (@instTopologicalSpaceMatrix (Fin j) (Fin k) _ (padicField v).canonicalTopologicalData.topology)
      (@Matrix.instMeasurableSpace (Fin j) (Fin k) _
        (@borel _ (padicField v).canonicalTopologicalData.topology))
      (@RankinSelberg.rectangularMeasure _ _ (padicField v).canonicalTopologicalData.topology
        (@borel _ (padicField v).canonicalTopologicalData.topology) ν j k) := by
    let T₀ := (padicField v).canonicalTopologicalData
    let := T₀.topology
    let := T₀.valuativeRel
    let := T₀.localField
    have := Langlands.NormalizedIntertwining.isTopologicalRing T₀
    let := T₀.secondCountableTopology
    let : MeasurableSpace (padicField v).Carrier := borel _
    have : BorelSpace (padicField v).Carrier := ⟨rfl⟩
    have : SigmaFinite ν.measure := inferInstance
    exact RankinSelberg.rectangularMeasure_isAddHaar ν j k
  have hex := BlockSwapCleared.exists_heq_isAddHaarMeasure
    (X := Matrix (Fin j) (Fin k) (FiniteCompletion F v))
    _ _ _ _ (congrArg (fun τ => @instTopologicalSpaceMatrix (Fin j) (Fin k) _ τ) ht)
    (congrArg (fun m => @Matrix.instMeasurableSpace (Fin j) (Fin k) _ m)
      (congrArg (@borel (FiniteCompletion F v)) ht))
    _ hHaar
  obtain ⟨μ, hμ, hμeq⟩ := hex
  exact ⟨μ, hμ, hμeq⟩

/-! ### The finite places -/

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

/-- The **finite-place normalized values**: for rational families `Q v` of normalized operators of
the interchange of the two blocks at the places `v` of `S`, the value at `y` of the normalized
operator of `Q v` at `s` on the section `f`, read in `PairSpace D Dd v` through `pairFlip`. -/
def finiteBlockSwapNormalizedValues (S : Finset (FinitePlace F)) (Q : ∀ v : S, FinFamily v.1) :
    ∀ v : S, ∀ s : ℂ, FiniteLocalGL F Nv v.1 →
      (padicData v.1).ShahidiSourceSpace hm hn s (π₁ v.1) (π₂ v.1) → PairSpace D Dd v.1 :=
  fun v s y f => pairFlip.symm (padicNormalizedValue v.1 (D.localFactor v.1).obj
    (Dd.localFactor v.1).obj (padicSmooth v.1 (D.localFactor v.1))
    (padicSmooth v.1 (Dd.localFactor v.1)) (Q v) s y f)

/-! ### The normalized factorization -/

variable {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'} {Pd : CuspidalSpectralPresentation.{u, u} Td}
  {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **The normalized factorization of the archimedean block-swap integral.** Let `e` be a finite
pair factor choice for `D` and a presentation `P₂` of `T'`, let `Dd.localComponent v` be
irreducible admissible at the places of `S`, let `μS v` be the Haar measures of the self-dual
measures `e.measure v`, and assume the flat factorization
`JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`. At every infinite place `i` let
`P₀ i`, `P' i` be presentations of the unnormalized and normalized operators with parameters
`ds i` for a parameter system `Sys i` with entire `ε`-factors and pair `L`-factors regular on right
half-planes. Then there are normalized presentations `Q₀ v`, `Q v` at the places of `S` (with the
certificate `IsNormalizedPresentationWith` for the pair factors of `e`) and nonzero constants
`cf v`, normalized presentations `P i` at the infinite places (with the same certificates as `P' i`)
and positive constants `κ i` with `μ i = κ i • (Sys i).selfDualMeasure (a i)`, and `a₁`, such that
for `Re s > a₁` all `Q v` are regular at the balanced parameter of `s` and all `P i` at
`placeParameter r t s`, and for every `g` there are flat data with: (i) the expansion of the flat
statement at every `s`; (ii) for `Re s > a₁`, under the hypotheses of the flat statement, the
product of the finite and archimedean normalizing denominators and the denominators of `Q v`,
`P i` times `blockSwapArchimedeanIntegral r t S φ s g` equals `jointCellFactor r t μ` times the
determinant characters and measure ratios, times `heightPower`, times the product of the
`cf v` times finite normalizing numerators and of the `κ i ^ #inversions` times archimedean
normalizing numerators, times `blockSwapFlatNormalizedSum` of `finiteBlockSwapNormalizedValues`
and `archimedeanBlockSwapNormalizedOperators`. -/
theorem blockSwapArchimedeanIntegral_normalized
    {h : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents D}
    {h₂ : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P₂}
    {hd : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd₂}
    (e : CuspidalPairFunctionalEquation.FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F))
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (hμS : ∀ v : S, HEq (μS v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v.1).canonicalTopologicalData.topology
      (@borel _ (padicField v.1).canonicalTopologicalData.topology) (e.measure v.1) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (hJ : JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ)
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (hε : ∀ i a xs ys, Differentiable ℂ (fun z => ((Sys i).pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ i xs ys (z : ℂ),
      (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + (Sys i).exponentRe x + (Sys i).exponentRe y) →
        ((Sys i).pairL xs ys).denominator z ≠ 0)
    (a : ∀ i : Index F, (placeField i)ˣ)
    {ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param}
    {P₀ P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)}
    (hP : ∀ i, IsNormalizedPresentationWith (Sys i) (a i) (B := blockShape r t)
      LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P' i)) :
    ∃ (Q₀ Q : ∀ v : S, FinFamily v.1) (cf : S → ℂ)
      (P : ∀ i, MeromorphicFamily
        (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
        (π i) (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
        (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
      (κ : Index F → ℝ≥0) (a₁ : ℝ),
      (∀ v : S, (letI := (padicField v.1).canonicalTopologicalData.topology;
          Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
            (e.additive v.1) ⟨e.measure v.1, e.measure_spec v.1⟩ (Equiv.swap (0 : Fin 2) 1)
            (twoBlocks v.1) (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
            (Q₀ v) (Q v)) ∧ cf v ≠ 0) ∧
      (∀ i, IsNormalizedPresentationWith (Sys i) (a i) (B := blockShape r t)
          LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P i) ∧
        0 < κ i ∧ (μ i).measure = κ i • ((Sys i).selfDualMeasure (a i)).measure) ∧
      (∀ s : ℂ, a₁ < s.re →
        (∀ v : S, (Q v).IsRegularAt
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) ∧
        ∀ i, (P i).IsRegularAt (placeParameter r t s)) ∧
      ∀ g : AdelicGL F N,
        ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
            (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
          (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
          (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
          ∀ s : ℂ,
            (∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
              (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
              twisted (r := r) (t := t) φ s
                  (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
                (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
                  (heightPower F r t s (blockSwapFiniteBase r t S g) *
                    ∑ j, jointTransport (fun _ => placeParameter r t s)
                      (cuspidalJointRealization e₀ e₁)
                      (Λ j (PiTensorProduct.tprod ℂ fun v =>
                        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                          (padicFlatShift D Dd v.1 0 s (f_fin j v)) (y v)) ⊗ₜ
                        PiTensorProduct.tprod ℂ fun i =>
                          flatTransport (compactPictureParameterIndependenceFor (placeField i))
                            (π i) (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g')) ∧
            (a₁ < s.re →
              ∃ _hmem : ∀ j v, padicFlatShift D Dd v.1 0 s (f_fin j v) ∈
                  (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v),
                Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
                    blockSwapTwistedKernel φ s g
                      (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
                  ((archimedeanOpenCellHaar F r t).prod
                    (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) →
                ∀ A : ∀ i, InducedMap (B := blockShape r t)
                    (B' := NormalizedIntertwining.permutedShape (blockShape r t)
                      LocalJacquet.swapBlocks) (π i)
                    (placeParameter r t s)
                    (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
                    (NormalizedIntertwining.permutedParameter (B := blockShape r t)
                      LocalJacquet.swapBlocks (placeParameter r t s)),
                  (∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
                    LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i)) →
                  ((∏ v, finiteBlockSwapNormalizingDenominator e v.1 s *
                        (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) *
                      ∏ i, archimedeanBlockSwapNormalizingDenominator Sys ds a i s *
                        (P i).den (placeParameter r t s)) *
                      blockSwapArchimedeanIntegral r t S φ s g =
                    ((jointCellFactor r t μ : ℝ) : ℂ) *
                      ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s
                            (padicBlockSwapPoint v.1 0 g) : ℂ) *
                          ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
                        (heightPower F r t s (blockSwapFiniteBase r t S g) *
                          (((∏ v, cf v * finiteBlockSwapNormalizingNumerator e v.1 s) *
                              ∏ i, (((κ i : ℝ) : ℂ) ^ Fintype.card
                                  (NormalizedIntertwining.InversionCoordinates (blockShape r t)
                                    LocalJacquet.swapBlocks)) *
                                archimedeanBlockSwapNormalizingNumerator Sys ds i s) *
                            blockSwapFlatNormalizedSum e₀ e₁ D Dd S
                              (finiteBlockSwapNormalizedValues D Dd S Q)
                              (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin
                              f_inf)))) := by
  have hfin := fun v : S => exists_localFactor_blockSwap_normalizedValue D e Dd v.1 (hI v) (hA v)
    (μS v) (hμS v)
  choose Q₀ Q cf af hQ using hfin
  have harch := exists_archimedean_blockSwap_regular_cleared Sys hε hL a hP μ
  obtain ⟨P, c, κ, hPc, hPs⟩ := harch
  have hcl := blockSwapArchimedeanIntegral_flat_cleared e₀ e₁ D Dd S μS μ hJ
    (max (∑ v, |af v|) c)
    (fun v s => finiteBlockSwapNormalizingDenominator e v.1 s *
      (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s))
    (fun v s => cf v * finiteBlockSwapNormalizingNumerator e v.1 s)
    (finiteBlockSwapNormalizedValues D Dd S Q)
    (fun v s hs f y => by
      have hs' : af v < s.re := BlockSwapCleared.lt_of_sum_abs_lt af v
        (lt_of_le_of_lt (le_max_left _ _) hs)
      have hY := ((hQ v).2.2 s hs').2 f y
      exact hY)
    (fun i s => archimedeanBlockSwapNormalizingDenominator Sys ds a i s *
      (P i).den (placeParameter r t s))
    (fun i s => ((κ i : ℝ) : ℂ) ^ Fintype.card
        (NormalizedIntertwining.InversionCoordinates (blockShape r t) LocalJacquet.swapBlocks) *
      archimedeanBlockSwapNormalizingNumerator Sys ds i s)
    (archimedeanBlockSwapNormalizedOperators P)
    (fun i s hs A hA f => by
      have hZ := (hPs s (lt_of_le_of_lt (le_max_right _ _) hs) i).2 A hA f
      exact hZ)
  obtain ⟨a₂, ha₂⟩ := hcl
  refine ⟨Q₀, Q, cf, P, κ, max a₂ (max (∑ v, |af v|) c), fun v => ⟨(hQ v).1, (hQ v).2.1⟩, hPc,
    ?_, fun g => ?_⟩
  · intro s hs
    have hs₀ : max (∑ v, |af v|) c < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    exact ⟨fun v => ((hQ v).2.2 s (BlockSwapCleared.lt_of_sum_abs_lt af v
      (lt_of_le_of_lt (le_max_left _ _) hs₀))).1,
      fun i => (hPs s (lt_of_le_of_lt (le_max_right _ _) hs₀) i).1⟩
  · have hg := ha₂ g
    obtain ⟨d, f_fin, Λ, f_inf, hfl⟩ := hg
    refine ⟨d, f_fin, Λ, f_inf, fun s => ⟨(hfl s).1, fun hs => ?_⟩⟩
    have hs₂ : a₂ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    exact (hfl s).2 hs₂

end Langlands.Global.CuspidalPairEisenstein
