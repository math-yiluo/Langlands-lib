import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerArchimedeanProduct
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceKernelCharacterProof
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceRootWeights
import Langlands.Covering.KazhdanPatterson.KPComplexRootCharacterExponent
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationConstruction
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationProof
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods

/-! # Complex local data for the rank-two residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField KTheory Langlands.Archimedean Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "Parameters" => Fin 2 → ℂ

section Splitting
variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]

set_option maxHeartbeats 1000000 in
/-- The trivial complex Hilbert pairing gives local splittings for the
given local topologies. -/
theorem exists_kpRankTwoWhittakerComplexSplitting
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v))) :
    ∃ j : KPComplexPlaceLiftFamily D₀, IsKPComplexPlaceSplitting D₀ j := by
  have hρ (w : NumberField.InfinitePlace K) : ρ (.inr w) = 1 :=
    kpComplexPlaceKernelCharacter K n hζ w 2 (IsTotallyComplex.isComplex w)
      (hc (.inr w)) (ρ (.inr w)) _ (Or.inr rfl) (hcoeff (.inr w))
  let L (w : NumberField.InfinitePlace K) := kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2
  let j : KPComplexPlaceLiftFamily D₀ := fun w =>
    (WeilHilbertSymbol.kpComplexPlaceSplitting hζ (IsTotallyComplex.isComplex w) 0 hc ρ hJ s hs
      (hρ w)).comp (L w).symm.toMonoidHom
  refine ⟨j, fun w => ?_⟩
  have he (g : G) : projection ((D₀).localCocycle (.inr w)) (j w g) = (L w).symm g := rfl
  refine ⟨?_, fun g => (L w).apply_symm_apply g⟩
  have hL : Continuous (L w).symm := by
    apply Units.continuous_map
    exact continuous_matrix fun i l =>
      (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex w)).symm.continuous.comp
          (continuous_apply l |>.comp (continuous_apply i))
  exact continuous_lift_of_isLocalHomeomorph (hπ (.inr w))
    (powerMapOpenAtOne_generalLinear 2 n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    ((D₀).localCocycle (.inr w)).ker_projection_le_center
    (((D₀).localCocycle (.inr w)).ker_projection_pow n
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)))
    (L w).symm.toMonoidHom hL (j w) he

end Splitting

local notation "Functions" => (G → ℂ)
variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "Place" => NumberField.InfinitePlace K

set_option maxHeartbeats 1600000 in
/-- Polar parameters for the inducing character, the corresponding
root-power parameters, and entire Jacquet continuations at all complex places. -/
theorem exists_kpRankTwoWhittakerComplexData
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (hω : letI := D.adelicTopology; Continuous ω)
    (χ : Fin 2 → Fin 2 → HeckeCharacter K)
    (hχ : ∀ i j : Fin 2, i < j → IsKPRootPowerHeckeCharacter D 0 ω i j (χ i j)) :
    ∃ (k : Place → Fin 2 → ℤ) (s : Place → Parameters),
      (∀ (w : Place) (d : Fin 2 → ℂˣ),
        (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
          ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
          ∏ i, kpComplexCharacter (k w i) (s w i) (d i)) ∧
      (∀ i l : Fin 2, i < l → ∀ (w : Place) (z : (Langlands.Global.InfiniteCompletion K w)ˣ),
        ((χ i l).infiniteComponent w z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k w i - k w l)) ((n : ℂ) * (s w i - s w l))
            (kpComplexPlaceUnit w z)) ∧
      ∃ J : Place → Parameters → Functions →ₗ[ℂ] ℂ,
        ∀ w, IsKPComplexEntireJacquetContinuation (k w) (J w) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let q (w : Place) := (D.localEmbedding (.inr w)).comp (j w)
  have hq (w : Place) : Continuous (q w) :=
    (D.continuous_localEmbedding hOpen (.inr w)).comp (hj w).1
  choose k s hdiag _ using fun w : Place => kpComplexPlaceFlatRestriction D 0
    (IsTotallyComplex.isComplex w) U ω hA hω (q w) (hj.rankTwo_projection D w) (hq w)
  refine ⟨k, s, hdiag, ?_, ?_⟩
  · intro i l hil w z
    obtain ⟨d, hd, hw, he⟩ := kpComplexPlaceRootWeights D 0 (IsTotallyComplex.isComplex w)
      hA (q w) (hj.rankTwo_projection D w) ω (k w) (s w) (hdiag w) i l _ (hχ i l hil)
    rw [← hw, ← he, ← hd z, d.character_eq, kpComplexCharacter,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.cpow_mul_ofReal_nonneg (norm_nonneg _), Real.rpow_two]
    rfl
  · exact Classical.skolem.mp fun w => exists_isKPComplexEntireJacquetContinuation
      kpComplexIntertwiningConvergence kpComplexJacquetEntireContinuation (k w)

end Langlands.KazhdanPatterson
