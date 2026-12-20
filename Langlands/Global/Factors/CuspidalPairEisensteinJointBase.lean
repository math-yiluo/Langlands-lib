import Langlands.Global.Factors.CuspidalPairEisensteinJointFlat

/-! # Flat factorization from joint expansions at parameter zero -/

noncomputable section

universe u w

open scoped TensorProduct Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis

open private padicSmooth modulusScaling
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData
local notation "B₀" => Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)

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
  (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T'))

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)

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

/-- The joint expansions needed to pass to the flat family, only at parameter
zero and the finite base points associated to the integral. -/
def HasJointBaseSections (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ) : Prop :=
  ∀ g, JointLocalSectionsStatement e₀ e₁ D Dd S φ 0 (blockSwapFiniteBase r t S g)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- **Flat joint local sections.** For every `g` there are `d`, Shahidi source sections
`f_fin j v` at the places `v ∈ S` at the base parameter `0`, linear maps `Λ_j` into the finite
parts of the two cusp forms and `K`-finite induced vectors `f_inf j i` at the base parameter
`placeParameter r t 0`, all independent of `s`, such that for every `s` the section near the base
point `h = blockSwapFiniteBase r t S g` is expanded through the flat shifts of the `f_fin j v` and
the flat transports of the `f_inf j i` to `s`, with the scalar `H^s(h)` in front of the sum. -/
theorem jointFlatSections_of_base (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (g : AdelicGL F N)
    (hJ : JointLocalSectionsStatement e₀ e₁ D Dd S φ 0 (blockSwapFiniteBase r t S g)) :
    ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
        (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
      (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
      (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
      ∀ (s : ℂ) (y : ∀ v : S, FiniteLocalGL F Nv v.1)
        (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
        twisted (r := r) (t := t) φ s
            (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
          (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
            (heightPower F r t s (blockSwapFiniteBase r t S g) *
              ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
                (Λ j (PiTensorProduct.tprod ℂ fun v =>
                  (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                    (padicFlatShift D Dd v.1 0 s (f_fin j v)) (y v)) ⊗ₜ
                  PiTensorProduct.tprod ℂ fun i =>
                    flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
                      (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g') := by
  obtain ⟨d, f, Λ, f_inf, hloc⟩ := hJ
  refine ⟨d, f, Λ, f_inf, fun s y g' => ?_⟩
  have hS : ∀ v ∈ S, comp F N v (jointInclusion N g' * blockSwapFiniteBase r t S g) = 1 := by
    intro v hv
    rw [map_mul, comp_blockSwapFiniteBase g hv, mul_one]
    change FiniteAdelicGL.localProjection F N v (AdelicGL.finite F N (jointInclusion N g')) = 1
    rw [finite_jointInclusion, map_one]
  have hH := heightPower_blockSemilocal_mul S s y hS
  rw [heightPower_jointInclusion_mul s g' (infinite_blockSwapFiniteBase S g)] at hH
  have hH' := (congrArg (heightPower F r t s) (mul_assoc (blockSemilocal r t S y)
    (jointInclusion N g') (blockSwapFiniteBase r t S g))).trans hH
  have h0 := hloc y g'
  have e1 : ∏ v : S, (determinantTwist (r := r) (t := t) v.1 0 (y v) : ℂ) = 1 :=
    Finset.prod_eq_one fun v _ => determinantTwist_zero v.1 (y v)
  have hφ := (twisted_zero (r := r) (t := t) φ _).symm.trans
    (h0.trans ((congrArg (fun c : ℂ => c * _) e1).trans (one_mul _)))
  have hΛ := fun j => linearMap_tprod_shahidiSourceEval_padicFlatShift D Dd S s (Λ j) (f j) y
  have hj : ∀ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
      (Λ j (PiTensorProduct.tprod ℂ fun v =>
        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
          (padicFlatShift D Dd v.1 0 s (f j v)) (y v)) ⊗ₜ
        PiTensorProduct.tprod ℂ fun i =>
          flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g' =
      (∏ v : S, (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v.1) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) (y v) : ℂ)) *
        ((∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun
            (placeParameter r t s - placeParameter r t 0) (g' i)) *
          jointTransport (fun _ => placeParameter r t 0) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (padicData v.1).shahidiSourceEval hm hn 0 (π₁ v.1) (π₂ v.1) (f j v) (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g') :=
    fun j => (congrArg (fun z => jointTransport (fun _ => placeParameter r t s)
        (cuspidalJointRealization e₀ e₁) (z ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
          flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g') (hΛ j)).trans
      (jointTransport_smul_tmul_flatTransport (fun _ => placeParameter r t 0)
        (fun _ => placeParameter r t s) _ _ _ (f_inf j) g')
  have hW : (∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun
        (placeParameter r t s - placeParameter r t 0) (g' i)) =
      ∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun (placeParameter r t s) (g' i) := by
    rw [placeParameter_zero, sub_zero]
  exact (congrArg₂ HMul.hMul hφ hH').trans (sum_mul_prod_mul_eq_prod_mul_sum _ _ _ _ _ _ _ hj hW)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Uniform flat factorization from a joint expansion at the base parameter. -/
theorem jointBlockSwapFlatFactorization_of_base (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (hbase : HasJointBaseSections e₀ e₁ D Dd S φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (hirr : ∀ i k, (π i k).IsIrreducibleAdmissible)
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ := by
  choose a ha using exists_shahidiSourceDomain_eq_top D Dd S hπ₁ hπ₁simple hπ₂ hπ₂simple μS
  refine (isSlotIntegrable_cuspidalJoint e₀ e₁ he₀ he₁ μ).elim fun c hc => ?_
  refine ⟨∑ v, |a v| + |c|, fun g => ?_⟩
  refine (jointFlatSections_of_base e₀ e₁ D Dd S g (hbase g)).elim fun d hd => ?_
  refine hd.elim fun f hf => ?_
  refine hf.elim fun Λ hΛ => ?_
  refine hΛ.elim fun f_inf hflat => ?_
  refine ⟨d, f, Λ, f_inf, fun s => ⟨hflat s, fun hs => ?_⟩⟩
  have hsum : 0 ≤ ∑ v, |a v| := Finset.sum_nonneg fun v _ => abs_nonneg (a v)
  have hsv (v : S) : a v < s.re :=
    lt_of_le_of_lt ((le_abs_self (a v)).trans
      (Finset.single_le_sum (fun w _ => abs_nonneg (a w)) (Finset.mem_univ v)))
      (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg c)) hs)
  have hcs : c < s.re :=
    lt_of_le_of_lt ((le_abs_self c).trans (le_add_of_nonneg_left hsum)) hs
  have hmem : ∀ j v, padicFlatShift D Dd v.1 0 s (f j v) ∈
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v) :=
    fun j v => Submodule.eq_top_iff'.mp (ha v s (hsv v)) _
  refine ⟨hmem, fun hInt A hA => ?_⟩
  have hloc : ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
      (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
      twisted (r := r) (t := t) φ s
          (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            ((heightPower F r t s (blockSwapFiniteBase r t S g) • Λ j)
              (PiTensorProduct.tprod ℂ fun v =>
                (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                  (padicFlatShift D Dd v.1 0 s (f j v)) (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ fun i =>
                flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
                  (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g' :=
    fun y g' => (hflat s y g').trans (congrArg (fun w => _ * w)
      (sum_apply_smul_tmul _ _ _ _ _ g').symm)
  have hsum' := blockSwapArchimedeanIntegral_eq_sum (r := r) (t := t) (φ := φ) e₀ e₁ D Dd S
    he₀ he₁ hirr s g μS μ (fun j v => ⟨padicFlatShift D Dd v.1 0 s (f j v), hmem j v⟩)
    (fun j => heightPower F r t s (blockSwapFiniteBase r t S g) • Λ j)
    (fun j i => flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
      (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) hloc hInt (hc s hcs) A hA
  exact hsum'.trans (congrArg (fun w => _ * (_ * w)) (sum_apply_smul_tmul _ _ _ _ _ _))

end Langlands.Global.CuspidalPairEisenstein
