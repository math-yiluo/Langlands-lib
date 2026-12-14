import Langlands.Covering.KazhdanPatterson.KPTracePowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceQuadraticProduct
import Langlands.Covering.KazhdanPatterson.KPStarFactorStability
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.FiniteCompletionLocalField
import Langlands.ClassFieldTheory.Global.Artin.AdicComparison

/-! # The finite-place sign factors in a characteristic polynomial field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Polynomial UniqueFactorizationMonoid CentralSimple.LocalGlobalEmbedding
open NumberField IsDedekindDomain Global Global.AdelicFunctoriality ClassFieldTheory.Global.Artin
open GlobalClassFieldTheory.Reciprocity LocalClassField
open scoped TensorProduct Classical FiniteExtension
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K))

set_option quotPrecheck false
local notation "B" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "F" => v.adicCompletion K
local notation "I" => FinitePlacesAbove L v

theorem kpTraceQuadraticSign_adic (a b : Kˣ) :
    kpQuadraticEntrySign (algebraMap K F (a : K)) (algebraMap K F (b : K)) =
      kpTraceQuadraticSign a b (.inl v) := by
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  rw [← adicComparison_algebraMap, ← adicComparison_algebraMap, kpQuadraticEntrySign_map,
    kpTraceQuadraticSign_inl, kpQuadraticEntrySign, dite_eq_left]
  · congr 1
    exact Units.ext rfl
  · simp

/-- The basis of the product of completions obtained from a global power basis. -/
def kpTraceCompletedBasis (b : PowerBasis K L) :
    PowerBasis F ((w : I) → w.1.adicCompletion L) :=
  (tensorPowerBasis F b).map (AlgEquiv.ofBijective (finiteTensorMap v)
    ((completedTensorComparison K L).1 v))

theorem kpTraceCompletedBasis_gen (b : PowerBasis K L) (w : I) :
    (kpTraceCompletedBasis v b).gen w = algebraMap L (w.1.adicCompletion L) b.gen :=
  finiteTensorMap_one_tmul v b.gen w

theorem kpTraceCompletedSigns (r : ℕ) (b : PowerBasis K L) (a d : Lˣ)
    (ha : b.gen = (a : L)) (hd : kpStarSecondEntry r (minpoly K b.gen) b.gen = (d : L)) :
    let χ := (minpoly K b.gen).map (algebraMap K F)
    ((normalizedFactors χ).map (kpStarSignFactor r χ)).prod =
      ∏ w : I, kpTraceQuadraticSign a d (.inl w.1) := by
  intro χ
  let p := kpTraceCompletedBasis v b
  have he : minpoly F p.gen = χ :=
    kpTraceTensor_minpoly b (AlgEquiv.ofBijective (finiteTensorMap v)
      ((completedTensorComparison K L).1 v))
  rw [← he, kpTracePowerFactors, Multiset.map_map, he]
  refine Finset.prod_congr rfl ?_
  intro w _
  change kpStarSignFactor r χ (minpoly F (p.gen w)) = _
  rw [kpStarSignFactor_eq_entrySign _ _ _ (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
    (kpTraceRootEquiv p w), kpTraceRootEquiv_root, ← kpTraceQuadraticSign_adic]
  have hg : p.gen w = algebraMap L (w.1.adicCompletion L) b.gen := kpTraceCompletedBasis_gen v b w
  rw [hg, ← ha, ← hd]
  congr 1
  unfold kpStarSecondEntry χ
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, map_mul, map_ofNat,
    aeval_map_algebraMap, ← aeval_algebraMap_apply, map_neg]

open private map_kpRootSumDiscriminant from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

local instance : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective

theorem kpTraceCompletedStarSign {r : ℕ} (x : GeneralLinear r K) (b : PowerBasis K L)
    (a d : Lˣ) (R : Kˣ) (hχ : x.val.charpoly = minpoly K b.gen)
    (ha : b.gen = (a : L)) (hd : kpStarSecondEntry r (minpoly K b.gen) b.gen = (d : L))
    (hR : kpRootSumDiscriminant x.val = (R : K)) :
    kpStarSign (Matrix.GeneralLinearGroup.map (algebraMap K B) x) =
      (∏ w : I, kpTraceQuadraticSign a d (.inl w.1)) * kpTraceQuadraticSign (-1) R (.inl v) := by
  have hm : generalLinearRingEquiv (adicComparison v) (Matrix.GeneralLinearGroup.map (algebraMap K B) x) =
      Matrix.GeneralLinearGroup.map (algebraMap K F) x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact adicComparison_algebraMap v (x.val i j)
  rw [← kpStarSign_ringEquiv B F (adicComparison v) r, hm]
  unfold kpStarSign
  dsimp only
  have hv : (Matrix.GeneralLinearGroup.map (algebraMap K F) x).val =
      x.val.map (algebraMap K F) := rfl
  rw [hv, Matrix.charpoly_map, hχ, kpTraceCompletedSigns v r b a d ha hd,
    ← map_kpRootSumDiscriminant, hR, ← kpTraceQuadraticSign_adic]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  rw [dite_eq_left (by simp), kpQuadraticEntrySign, dite_eq_left (by simp)]
  congr 2

end Langlands.KazhdanPatterson
