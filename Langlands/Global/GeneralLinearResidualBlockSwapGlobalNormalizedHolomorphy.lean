import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalizedMeromorphy
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness

/-! # Holomorphy of the global normalized block-swap value

The global normalized value `blockSwapGlobalNormalizedValue` does not depend, as a germ, on the
choice of the normalized presentations: if the normalized operators at all places of `S` and all
infinite places are holomorphic at the parameters of `z₀`, then near `z₀` the global normalized
value built from arbitrary normalized presentations agrees, off `z₀`, with a function holomorphic
at `z₀`. See the paired Markdown. -/

noncomputable section

universe u

open scoped TensorProduct Classical ENNReal NNReal Topology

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

private local instance : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :=
  borel _
private local instance : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩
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

open LocalFactor.Archimedean
open Langlands.Global.CuspidalPairFunctionalEquation (FinitePairFactorChoice
  HasIrreducibleAdmissibleComponents)
open Langlands.Global.CuspidalPairPoles (omittedPairDenominator completedPairEpsilonProduct
  FinitePairLChoice)
open Langlands.NormalizedIntertwining.Archimedean (realParameterSystem complexParameterSystem)
open RankinSelbergGlobal (rectangleMeasure)

/-! ### Scaling the normalized joint sum -/

omit [CompactSpace (AdeleQuotient F)] in
/-- A linear map into functions, evaluated at a point, takes `a • y` to `a` times the value at
`y`. -/
theorem BlockSwapHolomorphy.linearMap_apply_eq_mul {V X : Type*} [AddCommMonoid V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] (X → ℂ)) {x y : V} {a : ℂ} (h : x = a • y) (p : X) :
    Φ x p = a * Φ y p := by
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- Scaling the place vectors `Y j v` by `c v` and the archimedean vectors `Z j i` by `c' i`
multiplies the normalized joint sum by `∏ c v · ∏ c' i`. -/
theorem blockSwapNormalizedJointSum_smul (S : Finset (FinitePlace F)) (s : ℂ) (g : AdelicGL F N)
    {d : ℕ} (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (Y : Fin d → ∀ v : S, PairSpace D Dd v.1)
    (Z : Fin d → ∀ i, inducedKFinite (permutedBlocks (B := blockShape r t)
      LocalJacquet.swapBlocks (π i)) (NormalizedIntertwining.permutedParameter
        (B := blockShape r t) LocalJacquet.swapBlocks (placeParameter r t s)))
    (c : S → ℂ) (c' : Index F → ℂ) :
    blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ (fun j v => c v • Y j v)
        (fun j i => c' i • Z j i) =
      (∏ v, c v) * (∏ i, c' i) * blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ Y Z := by
  unfold blockSwapNormalizedJointSum
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.mul_sum _ _ _).symm
  have h₁ : PiTensorProduct.tprod ℂ (fun v => c v • Y j v) =
      (∏ v, c v) • PiTensorProduct.tprod ℂ (Y j) :=
    MultilinearMap.map_smul_univ _ _ _
  have h₂ : PiTensorProduct.tprod ℂ (fun i => c' i • Z j i) =
      (∏ i, c' i) • PiTensorProduct.tprod ℂ (Z j) :=
    MultilinearMap.map_smul_univ _ _ _
  refine BlockSwapHolomorphy.linearMap_apply_eq_mul _ ?_ _
  exact (congrArg₂ (fun x y => x ⊗ₜ[ℂ] y) ((congrArg (Λ j) h₁).trans (map_smul _ _ _))
    h₂).trans (TensorProduct.smul_tmul_smul _ _ _ _)

omit [CompactSpace (AdeleQuotient F)] in
/-- A linear map preserves an identity `c • a = d • b`. -/
theorem BlockSwapHolomorphy.smul_map_eq {W X F' : Type*} [AddCommMonoid W] [Module ℂ W]
    [AddCommMonoid X] [Module ℂ X] [FunLike F' W X] [LinearMapClass F' ℂ W X] (E : F')
    {a b : W} {c d : ℂ} (h : c • a = d • b) : c • E a = d • E b := by
  rw [← map_smul, ← map_smul, h]

omit [CompactSpace (AdeleQuotient F)] in
/-- An identity `c • f₁ = d • f₂` of intertwining maps holds pointwise. -/
theorem BlockSwapHolomorphy.intertwining_smul_apply_eq {A G V W : Type*} [CommSemiring A]
    [Monoid G] [AddCommMonoid V] [AddCommMonoid W] [Module A V] [Module A W]
    {ρ : Representation A G V} {σ : Representation A G W} {f₁ f₂ : ρ.IntertwiningMap σ}
    {c d : A} (h : c • f₁ = d • f₂) (x : V) : c • f₁ x = d • f₂ x := by
  rw [← Representation.IntertwiningMap.smul_apply, ← Representation.IntertwiningMap.smul_apply, h]

/-! ### Cross identities of two normalized presentations -/

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- **Normalized values of two presentations.** Let `P₀`, `P₁` be smooth representations of
`GL_{r+1}` and `GL_{t+1}` at a finite place `v`, read for the canonical topology of
`padicField v`, and let `Q`, `Q'` both present the normalized operator of the interchange of the
two blocks for the self-dual Haar measure `ν` of `ψv`. Then
`Q'.den • (value of Q) = Q.den • (value of Q')` for the normalized values
`padicNormalizedValue` at every `s`, `y` and source vector `f`. -/
theorem padicNormalizedValue_cross (v : FinitePlace F)
    (P₀ : Rep.{u} ℂ (FiniteLocalGL F (r + 1) v)) (P₁ : Rep.{u} ℂ (FiniteLocalGL F (t + 1) v))
    (h₀ : @IsSmooth ℂ (FiniteLocalGL F (r + 1) v) P₀.V _ _ _ _
      ((padicData v).generalLinearTopology (r + 1)) P₀.ρ)
    (h₁ : @IsSmooth ℂ (FiniteLocalGL F (t + 1) v) P₁.V _ _ _ _
      ((padicData v).generalLinearTopology (t + 1)) P₁.ρ)
    (ψv : letI := (padicData v).topology; UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicData v) ψv)
    (Q Q' : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        (Langlands.NormalizedIntertwining.permutedBlocks (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀)
            (canonRep v (t + 1) P₁ h₁)))
        id (Langlands.NormalizedIntertwining.permutedParameter (Equiv.swap (0 : Fin 2) 1)))
    (hQ : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v) ψv ν
        (Equiv.swap (0 : Fin 2) 1)
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        Q)
    (hQ' : letI := (padicData v).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v) ψv ν
        (Equiv.swap (0 : Fin 2) 1)
        (Classification.twoBlockFactors hm hn (canonRep v (r + 1) P₀ h₀) (canonRep v (t + 1) P₁ h₁))
        Q')
    (s : ℂ) (y : FiniteLocalGL F Nv v) (f : (padicData v).ShahidiSourceSpace hm hn s P₀.ρ P₁.ρ) :
    Q'.denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) •
        padicNormalizedValue v P₀ P₁ h₀ h₁ Q s y f =
      Q.denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) •
        padicNormalizedValue v P₀ P₁ h₀ h₁ Q' s y f := by
  have hc := Langlands.NormalizedIntertwining.normalizedPresentation_cross_eq hQ hQ'
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
  unfold padicNormalizedValue Langlands.NormalizedIntertwining.repNormalizedValue
    Langlands.NormalizedIntertwining.balancedNormalizedValue
  exact BlockSwapHolomorphy.smul_map_eq _
    (BlockSwapHolomorphy.intertwining_smul_apply_eq hc _)

set_option maxHeartbeats 1000000 in
/-- **Finite places.** If `Q v` and `Q' v` both present the normalized operator at every place `v`
of `S`, then `Q'.den • (value of Q) = Q.den • (value of Q')` for the place vectors
`finiteBlockSwapNormalizedValues`. -/
theorem finiteBlockSwapNormalizedValues_cross (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q Q' : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v))
    (hQ' : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q' v))
    (v : S) (s : ℂ) (y : FiniteLocalGL F Nv v.1)
    (f : (padicData v.1).ShahidiSourceSpace hm hn s (π₁ v.1) (π₂ v.1)) :
    (Q' v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) •
        finiteBlockSwapNormalizedValues D Dd S Q v s y f =
      (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) •
        finiteBlockSwapNormalizedValues D Dd S Q' v s y f :=
  BlockSwapHolomorphy.smul_map_eq _ (padicNormalizedValue_cross v.1 (D.localFactor v.1).obj
    (Dd.localFactor v.1).obj (padicSmooth v.1 (D.localFactor v.1))
    (padicSmooth v.1 (Dd.localFactor v.1)) (ψv v) (ν v) (Q v) (Q' v) (hQ v) (hQ' v) s y f)

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1000000 in
/-- **Infinite places.** If two families `P`, `P'` at the infinite places satisfy the cross
identities `P'.den • P.num = P.den • P'.num`, the same identity holds for their open-cell
operators. -/
theorem archimedeanBlockSwapNormalizedOperators_cross
    (P P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (h : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x)
    (i : Index F) (s : ℂ) (f : inducedKFinite (π i) (placeParameter r t s)) :
    (P' i).den (placeParameter r t s) • archimedeanBlockSwapNormalizedOperators P i s f =
      (P i).den (placeParameter r t s) • archimedeanBlockSwapNormalizedOperators P' i s f :=
  congrArg (fun A => (A.val : _ →ₗ[ℂ] _) _) (h i _)

/-! ### The global cross identity -/

set_option maxHeartbeats 2000000 in
/-- **The cross identity of the flat normalized sums.** For two systems `(Q, P)` and `(Q', P')` of
normalized presentations, the normalizing denominator of `(Q', P')` times the flat normalized
sum of `(Q, P)` equals the normalizing denominator of `(Q, P)` times the flat normalized sum of
`(Q', P')`. At the finite places `Q v`, `Q' v` both present the normalized operator; at the
infinite places `P i`, `P' i` satisfy the cross identities of their cleared numerators. -/
theorem blockSwapFlatNormalizedSum_cross (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q Q' : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v))
    (hQ' : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q' v))
    (P P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hP : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x)
    (s : ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) :
    blockSwapGlobalNormalizingDenominator D Dd S Q' P' s *
        blockSwapFlatNormalizedSum e₀ e₁ D Dd S (finiteBlockSwapNormalizedValues D Dd S Q)
          (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf =
      blockSwapGlobalNormalizingDenominator D Dd S Q P s *
        blockSwapFlatNormalizedSum e₀ e₁ D Dd S (finiteBlockSwapNormalizedValues D Dd S Q')
          (archimedeanBlockSwapNormalizedOperators P') s g Λ f_fin f_inf := by
  unfold blockSwapGlobalNormalizingDenominator blockSwapFlatNormalizedSum
  refine (blockSwapNormalizedJointSum_smul e₀ e₁ D Dd S s g Λ _ _
    (fun v => (Q' v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s))
    (fun i => (P' i).den (placeParameter r t s))).symm.trans
      (Eq.trans ?_ (blockSwapNormalizedJointSum_smul e₀ e₁ D Dd S s g Λ _ _
        (fun v => (Q v).denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s))
        (fun i => (P i).den (placeParameter r t s))))
  exact congrArg₂ (blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ)
    (funext fun j => funext fun v => finiteBlockSwapNormalizedValues_cross D Dd S ψv ν Q Q' hQ hQ'
      v s _ _)
    (funext fun j => funext fun i => archimedeanBlockSwapNormalizedOperators_cross P P' hP i s _)

omit [CompactSpace (AdeleQuotient F)] in
/-- Two quotients with the same constant factors agree when the cross identity of their last
factors holds and both denominators are nonzero. -/
theorem BlockSwapHolomorphy.div_eq_div_of_cross {X Y H C A B a b : ℂ} (h : b * A = a * B)
    (ha : a ≠ 0) (hb : b ≠ 0) : X * (Y * (H * (C * A))) / a = X * (Y * (H * (C * B))) / b := by
  rw [div_eq_div_iff ha hb]
  linear_combination (X * Y * H * C) * h

set_option maxHeartbeats 2000000 in
/-- **Independence of the presentations.** Under the hypotheses of
`blockSwapFlatNormalizedSum_cross`, at every `s` at which the normalizing denominators of both
systems `(Q, P)` and `(Q', P')` are nonzero, the global normalized values of the two systems
agree. -/
theorem blockSwapGlobalNormalizedValue_eq_of_cross (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (Q Q' : ∀ v : S, FinFamily v.1)
    (hQ : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q v))
    (hQ' : ∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) (Q' v))
    (P P' : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (hP : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (s : ℂ) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0))
    (hden : blockSwapGlobalNormalizingDenominator D Dd S Q P s ≠ 0)
    (hden' : blockSwapGlobalNormalizingDenominator D Dd S Q' P' s ≠ 0) :
    blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf =
      blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q' P' cf κ s g Λ f_fin f_inf :=
  BlockSwapHolomorphy.div_eq_div_of_cross
    (blockSwapFlatNormalizedSum_cross e₀ e₁ D Dd S ψv ν Q Q' hQ hQ' P P' hP s g Λ f_fin f_inf)
    hden hden'

/-! ### Holomorphy at points of holomorphy of the local normalized operators -/

omit [CompactSpace (AdeleQuotient F)] in
/-- The local normalized operators of the interchange of the two blocks are holomorphic at `z₀`:
at every place `v` of `S` the normalized operator `N(w, ·)` of the two blocks of the local
factors of `D` and `Dd` at `v`, for the character `ψv v` and its self-dual measure `ν v`, is
holomorphic at the balanced parameter of `z₀`, and at every infinite place `i` the normalized
operator of the blocks `π i` for the standard parameter system and the character of the unit
`a i` is holomorphic at `placeParameter r t z₀`. -/
def IsBlockSwapLocalNormalizedHolomorphicAt (S : Finset (FinitePlace F))
    (ψv : ∀ v : S, letI := (padicData v.1).topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar (padicData v.1) (ψv v))
    (π : ∀ i : Index F, Blocks (placeField i) (blockShape r t))
    (a : ∀ i : Index F, (placeField i)ˣ) (z₀ : ℂ) : Prop :=
  (∀ v : S, letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedHolomorphicAt.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1)
        (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z₀)) ∧
    ∀ i, Langlands.NormalizedIntertwining.Archimedean.IsNormalizedHolomorphicAt
      (standardPlaceSystem i) (a i) (B := blockShape r t) LocalJacquet.swapBlocks (π i)
      (placeParameter r t z₀)

set_option maxHeartbeats 4000000 in
/-- **Holomorphy of the global normalized value.** Let `Q v` be normalized presentations at the
places `v` of `S`, presented with `Q₀ v` as in `IsFiniteBlockSwapNormalizedPresentation`, where
the local components of `D` and `Dd` at `v` are irreducible and admissible, and let `P i` be
normalized presentations for the standard parameter systems and the units `a i` at the infinite
places, whose target blocks are admissible. Assume that at every infinite place the normalizing
numerator and denominator do not depend on the choice of Langlands parameters of the blocks.
If all local normalized operators are holomorphic at a point `z₀`
(`IsBlockSwapLocalNormalizedHolomorphicAt`), then the global normalized value of `(Q, P)`, as a
function of `s`, agrees on a punctured neighbourhood of `z₀` with a function analytic at `z₀`. -/
theorem exists_analyticAt_eventuallyEq_blockSwapGlobalNormalizedValue
    (S : Finset (FinitePlace F))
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
    (a : ∀ i, (placeField i)ˣ)
    (hP : ∀ i, Langlands.NormalizedIntertwining.Archimedean.IsNormalizedPresentation
      (standardPlaceSystem i) (a i) (B := blockShape r t) LocalJacquet.swapBlocks (π i) (P i))
    (huniq : ∀ i ds ds',
      Langlands.NormalizedIntertwining.Archimedean.IsBlockParameters (standardPlaceSystem i)
        (π i) ds →
      Langlands.NormalizedIntertwining.Archimedean.IsBlockParameters (standardPlaceSystem i)
        (π i) ds' →
      Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator (standardPlaceSystem i)
          LocalJacquet.swapBlocks ds =
        Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator
          (standardPlaceSystem i) LocalJacquet.swapBlocks ds' ∧
      Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator (standardPlaceSystem i)
          LocalJacquet.swapBlocks ds (a i) =
        Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator
          (standardPlaceSystem i) LocalJacquet.swapBlocks ds' (a i))
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (cf : S → ℂ) (κ : Index F → ℝ≥0) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) (z₀ : ℂ)
    (hz : IsBlockSwapLocalNormalizedHolomorphicAt D Dd S ψv ν π a z₀) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧
      (fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf)
        =ᶠ[𝓝[≠] z₀] G := by
  obtain ⟨hQz, hPz⟩ := hz
  have hQz' : ∀ v : S, ∃ Q' : FinFamily v.1, (letI := (padicData v.1).topology;
      Langlands.NormalizedIntertwining.IsNormalizedPresentation.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) Q') ∧
      Q'.IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z₀) := hQz
  choose Q' hQ'p hQ'reg using hQz'
  have hQ'w : ∀ v : S, ∃ (L' : Fin 2 → Fin 2 → Polynomial ℂ) (ε' : Fin 2 → Fin 2 → ℂˣ × ℤ)
      (Q₀' : FinFamily v.1), letI := (padicData v.1).topology
      Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v.1)
        (ψv v) (ν v) (Equiv.swap (0 : Fin 2) 1) (twoBlocks v.1) L' ε' Q₀' (Q' v) := hQ'p
  choose L' ε' Q₀' hQ'w using hQ'w
  have hPz' : ∀ i, ∃ P' : MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks),
      Langlands.NormalizedIntertwining.Archimedean.IsNormalizedPresentation
        (standardPlaceSystem i) (a i) (B := blockShape r t) LocalJacquet.swapBlocks (π i) P' ∧
      P'.IsRegularAt (placeParameter r t z₀) := hPz
  choose P' hP'p hP'reg using hPz'
  have hcross : ∀ i x, (P' i).den x • (P i).num x = (P i).den x • (P' i).num x := fun i =>
    Langlands.NormalizedIntertwining.Archimedean.normalizedPresentation_cross_eq_of_factors_eq
      (standardPlaceSystem i) (differentiable_standardPlaceSystem_pairEpsilon i (a i))
      (huniq i) (hP i) (hP'p i)
  have hden' : ∀ᶠ s in 𝓝 z₀, blockSwapGlobalNormalizingDenominator D Dd S Q' P' s ≠ 0 :=
    (differentiable_blockSwapGlobalNormalizingDenominator D Dd S Q' P').continuous.continuousAt
      |>.eventually_ne (blockSwapGlobalNormalizingDenominator_ne_zero D Dd S Q' P' hQ'reg hP'reg)
  rcases ((differentiable_blockSwapGlobalNormalizingDenominator D Dd S Q P).analyticAt
    z₀).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h0] with s hs
    exact div_eq_zero_iff.mpr (Or.inr hs)
  · refine ⟨fun s => blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q' P' cf κ s g Λ f_fin f_inf,
      (meromorphic_blockSwapGlobalNormalizedValue e₀ e₁ D Dd S hI₀ hA₀ hI₁ hA₁ ψv ν L' ε' Q₀' Q'
        hQ'w P' hadm μS μ cf κ g Λ f_fin f_inf).2 z₀ hQ'reg hP'reg, ?_⟩
    filter_upwards [hne, nhdsWithin_le_nhds hden'] with s hs hs'
    exact blockSwapGlobalNormalizedValue_eq_of_cross e₀ e₁ D Dd S ψv ν Q Q'
      (fun v => (hQ v).isNormalizedPresentation) hQ'p P P' hcross μS μ cf κ s g Λ f_fin f_inf
      hs hs'

end Langlands.Global.CuspidalPairEisenstein
