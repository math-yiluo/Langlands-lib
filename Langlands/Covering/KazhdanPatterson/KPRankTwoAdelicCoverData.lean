import Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyProof
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceKernelCharacterProof
import Langlands.Covering.KazhdanPatterson.KPMilnorKernelProof
import Langlands.Covering.KazhdanPatterson.KernelCoefficients
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # The rank-two adelic cover at parameter zero -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain NumberField KTheory Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Covering.BrylinskiDeligne
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- Local Steinberg pushout and topology data for the adelic `GL₂` cover at `c = 0`. -/
structure KPRankTwoAdelicCoverData (hζ : (primitiveRoots n K).Nonempty) where
  hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v))
  ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K
  hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹
  J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))
  hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v)
  split : ∀ v, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension
  split_right : ∀ v (x : J v), (split v x).right = x.val
  localTopology : let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ split split_right
    ∀ v, TopologicalSpace (D.localCocycle v).Extension
  localTopologicalGroup :
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ split split_right
    ∀ v, @IsTopologicalGroup (D.localCocycle v).Extension (localTopology v) _
  isOpen_liftedLevel :
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ split split_right
    ∀ᶠ v in cofinite, @IsOpen _ (localTopology v) (D.liftedLevel v : Set (D.localCocycle v).Extension)
  isLocalHomeomorph_projection :
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ split split_right
    ∀ v, @IsLocalHomeomorph _ _ (localTopology v) _ (projection (D.localCocycle v))

namespace KPRankTwoAdelicCoverData

variable {hζ : (primitiveRoots n K).Nonempty}

/-- The adelic cocycle formed from the local data at `c = 0`. -/
abbrev datum (C : KPRankTwoAdelicCoverData hζ) :=
  WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 C.hc C.ρ C.hJ C.split C.split_right

theorem torusQuotientProjection_injective :
    Function.Injective (typeATorusQuotientProjection 2 K) :=
  typeATorusQuotientProjection_injective_of_milnorKernel (kpMilnorKernel K 0)

/-- The rational splitting of the adelic cover. -/
def rationalLift (C : KPRankTwoAdelicCoverData hζ) :=
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 C.hc C.ρ C.hJ C.split C.split_right
    C.hcoeff torusQuotientProjection_injective

theorem projection_rationalLift (C : KPRankTwoAdelicCoverData hζ) (g : RationalGL K 2) :
    kpNumberFieldAdelicProjection C.datum (C.rationalLift g) = AdelicGL.rational K 2 g :=
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.split
    C.split_right C.hcoeff torusQuotientProjection_injective g

omit [NumberField K] [NeZero n] in
private theorem coefficients_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

set_option maxHeartbeats 600000 in
/-- The local data exist by Matsumoto's theorem, the inverse Hilbert pairing and
the number-field cover topology theorem. -/
theorem nonempty (hζ : (primitiveRoots n K).Nonempty) :
    Nonempty (KPRankTwoAdelicCoverData hζ) := by
  classical
  let F := placeCompletion K
  have hM (v : KTheory.NumberFieldPlace K) :
      SteinbergGroup.HasMatsumotoKernel (typeASteinbergProjection 2 (F v))
        (Set.range (TypeARoot.simple (m := 2))) (MilnorK2.symbol (F v)) := by
    let _ : Infinite (F v) := Infinite.of_injective _ (algebraMap K (F v)).injective
    exact kpMilnorKernel (F v) 0
  choose e he using fun v => (hM v).2
  let hc := fun v => (hM v).1
  let H := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ
  have hH (v : KTheory.NumberFieldPlace K) (a b : (F v)ˣ) (hab : (a : F v) + (b : F v) = 1) :
      H v a b = 1 := by
    change WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b = 1
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply, (placeSteinbergSymbol hζ v).swap]
    exact inv_eq_one.mpr ((placeSteinbergSymbol hζ v).steinberg a b hab)
  let ρ := fun v => milnorKernelCoefficient (r := 0) (H v) (hH v) (e v)
  have hcoeff (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (F v)ˣ) :
      ρ v (typeASteinbergDefect α a b) = (H v a b)⁻¹ := by
    have hn : (n : F v) ≠ 0 := by
      rw [← map_natCast (algebraMap K (F v))]
      exact (map_ne_zero (algebraMap K (F v))).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    refine steinbergDefectCoefficient_of_one (hc v) (ρ v) n
      hn coefficients_pow (H v)⁻¹
      (TypeARoot.simple (0 : Fin 2)) ?_ α a b
    intro x y
    exact milnorKernelCoefficient_simpleDefect _ _ _ (fun i a b =>
      Subtype.ext (he v (TypeARoot.simple i) ⟨i, rfl⟩ a b)) 0 x y
  let _ : Infinite (Langlands.Global.FinitePlace K) := numberField_finitePlaces_infinite K
  let v : Langlands.Global.FinitePlace K := Classical.ofNonempty
  obtain ⟨Dv, _⟩ := exists_integral_localSplitData (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) 0 (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (kpFinitePlace_rootsOfUnity_pow v)
  obtain ⟨J, hJ, s, hs, τ, hgrp, hOpen, hπ, _⟩ :=
    kpNumberFieldCoverTopology K n hζ 2 0 hc ρ hcoeff v Dv
  exact ⟨⟨hc, ρ, hcoeff, J, hJ, s, hs, τ, hgrp, hOpen, hπ⟩⟩

/-- At every complex place the split local cover admits the continuous
homomorphic section required for the finite Whittaker expression. -/
theorem exists_complexPlaceLiftFamily [IsTotallyComplex K] (C : KPRankTwoAdelicCoverData hζ) :
    letI := C.localTopology
    ∃ j : KPComplexPlaceLiftFamily C.datum, IsKPComplexPlaceSplitting C.datum j := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let hw (w : NumberField.InfinitePlace K) := IsTotallyComplex.isComplex w
  have hρ (w : NumberField.InfinitePlace K) : C.ρ (.inr w) = 1 :=
    kpComplexPlaceKernelCharacter K n hζ w 2 (hw w) (C.hc (.inr w)) (C.ρ (.inr w)) _
      (Or.inr rfl) (C.hcoeff (.inr w))
  let e (w : NumberField.InfinitePlace K) := kpComplexPlaceLinearEquiv (hw w) 2
  let j : KPComplexPlaceLiftFamily C.datum := fun w =>
    (WeilHilbertSymbol.kpComplexPlaceSplitting hζ (hw w) 0 C.hc C.ρ C.hJ C.split C.split_right
      (hρ w)).comp (e w).symm.toMonoidHom
  have hj (w : NumberField.InfinitePlace K) (g : Langlands.GeneralLinear 2 ℂ) :
      projection (C.datum.localCocycle (.inr w)) (j w g) = (e w).symm g := rfl
  refine ⟨j, fun w => ⟨?_, fun g => (congrArg (e w) (hj w g)).trans ((e w).apply_symm_apply g)⟩⟩
  have hec : Continuous (e w).symm := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex (hw w)).symm.continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))
  exact continuous_lift_of_isLocalHomeomorph (C.isLocalHomeomorph_projection (.inr w))
    (powerMapOpenAtOne_generalLinear 2 n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (C.datum.localCocycle (.inr w)).ker_projection_le_center
    ((C.datum.localCocycle (.inr w)).ker_projection_pow n coefficients_pow)
    (e w).symm.toMonoidHom hec (j w) (hj w)

end KPRankTwoAdelicCoverData
end Langlands.KazhdanPatterson
