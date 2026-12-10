import Langlands.Global.Factors.CuspidalPairEisensteinJointFactorization
import Langlands.Representation.NormalizedIntertwining.ShahidiNormalizedTopology
import Langlands.Global.GeneralLinearResidualBlockSwapFiniteNormalizationData

/-! # Shahidi's operator at a finite place against the normalized numerator -/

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



open CompletionPadic (padicField)

/- A representation `P` of `GL_k` of the completion at `v` with a proof `h` of smoothness for the
canonical p-adic topology, as a smooth representation for that topology. It is written as a literal
structure so that its underlying representation reduces to `P` without unfolding topologies. -/
set_option quotPrecheck false in
local notation "canonRep" v:max k:max P:max h:max =>
  @CategoryTheory.ObjectProperty.FullSubcategory.mk _ _
    (@smoothRepProperty ℂ (Langlands.GeneralLinear k (padicField v).Carrier) _ _
      ((padicData v).generalLinearTopology k)) P h

local notation "τ₂" => (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
local notation "bal" => Langlands.NormalizedIntertwining.balancedTwoBlockParameter

/-- The normalized value at the finite place `v`, for representations `P₀`, `P₁` of the
completion's `GL_{r+1}`, `GL_{t+1}` with proofs `h₀`, `h₁` of smoothness for the canonical p-adic
topology, as a vector of the tensor product `P₁ ⊗ P₀` of their underlying spaces. -/
def padicNormalizedValue (v : FinitePlace F)
    (P₀ : Rep.{u} ℂ (FiniteLocalGL F (r + 1) v)) (P₁ : Rep.{u} ℂ (FiniteLocalGL F (t + 1) v))
    (h₀ : @IsSmooth ℂ (FiniteLocalGL F (r + 1) v) P₀.V _ _ _ _
      ((padicData v).generalLinearTopology (r + 1)) P₀.ρ)
    (h₁ : @IsSmooth ℂ (FiniteLocalGL F (t + 1) v) P₁.V _ _ _ _
      ((padicData v).generalLinearTopology (t + 1)) P₁.ρ)
    (Q : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        (Langlands.NormalizedIntertwining.permutedBlocks τ₂
          (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀)
            (canonRep v (t + 1) P₁ h₁)))
        id (Langlands.NormalizedIntertwining.permutedParameter τ₂))
    (s : ℂ) (g : FiniteLocalGL F Nv v)
    (f : (padicData v).ShahidiSourceSpace hm hn s P₀.ρ P₁.ρ) :
    PiTensorProduct ℂ (Shahidi.pairCarrier P₁.V P₀.V) :=
  Langlands.NormalizedIntertwining.repNormalizedValue
    (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁) Q s g f

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- **Finite places.** Let `P₀`, `P₁` be representations of `GL_{r+1}` and `GL_{t+1}` of the
completion at `v`, smooth for the canonical p-adic topology by `h₀`, `h₁`, and let `Q` be a
normalized presentation for the interchange of the two blocks `(P₀, P₁)` with witnesses `L`, `e`
for `ψ_v` and the self-dual measure `ν`, and central characters `ω`. For a measure `μ` on the
rectangular matrices over the completion equal to the product of `ν`, there is `a` such that for
`Re s > a`, Shahidi's operator for `μ`, read in pair order through `pairFlip`, times
`L-denominator · Q.denAt` is `c · L-numerator` times the normalized value. -/
theorem exists_padicBlockSwap_normalized (v : FinitePlace F)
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
        (Langlands.NormalizedIntertwining.permutedBlocks τ₂
          (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀)
            (canonRep v (t + 1) P₁ h₁)))
        id (Langlands.NormalizedIntertwining.permutedParameter τ₂))
    (hω : letI := (padicData v).topology
      ∀ i, Classification.HasScalarCharacter
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁)
          i).representation GeneralLinear.scalar (ω i))
    (hQ : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v) ψv ν τ₂
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        L e Q₀ Q)
    (μ : Measure (Rect v)) [μ.IsAddHaarMeasure]
    (hμ : HEq μ (@RankinSelberg.rectangularMeasure _ _ (padicData v).topology
      (@borel _ (padicData v).topology) ν.val (t + 1) (r + 1))) :
    ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      ∀ (f : (padicData v).shahidiSourceDomain hm hn s P₀.ρ P₁.ρ μ) (g : FiniteLocalGL F Nv v),
        (Langlands.NormalizedIntertwining.normalizingDenominator (padicData v) τ₂ L e (bal s) *
            Q.denAt (bal s)) •
          pairFlip.symm ((padicData v).shahidiTargetEval hm hn s P₀.ρ P₁.ρ
            ((padicData v).shahidiIntertwining hm hn s P₀.ρ P₁.ρ (modulusScaling v μ) h₀ h₁ f) g) =
        (((ω 0 (-1) : ℂ) ^ (t + 1))⁻¹ *
            Langlands.NormalizedIntertwining.normalizingNumerator (padicData v) τ₂ L (bal s)) •
          pairFlip.symm (padicNormalizedValue v P₀ P₁ h₀ h₁ Q s g f.val) := by
  have hmF : (inferInstance : MeasurableSpace (FiniteCompletion F v)) =
      @borel _ (padicData v).topology :=
    congrArg (@borel (FiniteCompletion F v)) (CompletionPadic.completion_topology_eq v)
  have hex := Langlands.NormalizedIntertwining.exists_shahidiTargetEval_eq_repNormalizedValue
    (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁) ψv ν ω L e Q₀ Q hω hQ h₀ h₁ _ hmF
  have hex2 := hex μ hμ (modulusScaling v μ)
  obtain ⟨-, a, ha⟩ := hex2
  refine ⟨a, fun s hs f g => ?_⟩
  have h := ha s hs f g
  rw [← map_smul, ← map_smul]
  exact congrArg _ h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **Finite places, for the local factors of cuspidal presentations.** The case of
`exists_padicBlockSwap_normalized` for the local factors `D.localFactor v`, `Dd.localFactor v` of
spectral presentations, with Shahidi's operator written for their representations and the
smoothness proofs `padicSmooth`, as in the joint factorization of the block-swap integral. -/
theorem exists_localFactor_blockSwap_normalized (D : CuspidalSpectralPresentation.{u, u} T)
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T')) (v : FinitePlace F)
    (ψv : letI := (padicData v).topology; UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicData v) ψv)
    (ω : Fin 2 → ((padicField v).Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → Polynomial ℂ) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors hm hn
          (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
          (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
        (Langlands.NormalizedIntertwining.permutedBlocks τ₂
          (Classification.twoBlockFactors hm hn
            (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
            (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))))
        id (Langlands.NormalizedIntertwining.permutedParameter τ₂))
    (hω : letI := (padicData v).topology
      ∀ i, Classification.HasScalarCharacter
        (Classification.twoBlockFactors hm hn
          (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
          (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))
          i).representation GeneralLinear.scalar (ω i))
    (hQ : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v) ψv ν τ₂
        (Classification.twoBlockFactors hm hn
          (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
          (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
        L e Q₀ Q)
    (μ : Measure (Rect v)) [μ.IsAddHaarMeasure]
    (hμ : HEq μ (@RankinSelberg.rectangularMeasure _ _ (padicData v).topology
      (@borel _ (padicData v).topology) ν.val (t + 1) (r + 1))) :
    ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      ∀ (f : (padicData v).shahidiSourceDomain hm hn s (SmoothRep.representation (D.localFactor v))
          (SmoothRep.representation (Dd.localFactor v)) μ) (g : FiniteLocalGL F Nv v),
        (Langlands.NormalizedIntertwining.normalizingDenominator (padicData v) τ₂ L e (bal s) *
            Q.denAt (bal s)) •
          pairFlip.symm ((padicData v).shahidiTargetEval hm hn s
            (SmoothRep.representation (D.localFactor v)) (SmoothRep.representation (Dd.localFactor v))
            ((padicData v).shahidiIntertwining hm hn s (SmoothRep.representation (D.localFactor v))
              (SmoothRep.representation (Dd.localFactor v)) (modulusScaling v μ)
              (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) f) g) =
        (((ω 0 (-1) : ℂ) ^ (t + 1))⁻¹ *
            Langlands.NormalizedIntertwining.normalizingNumerator (padicData v) τ₂ L (bal s)) •
          pairFlip.symm (padicNormalizedValue v (D.localFactor v).obj (Dd.localFactor v).obj
            (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) Q s g f.val) :=
  exists_padicBlockSwap_normalized v (D.localFactor v).obj (Dd.localFactor v).obj
    (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) ψv ν ω L e Q₀ Q hω hQ μ hμ

end Langlands.Global.CuspidalPairEisenstein
