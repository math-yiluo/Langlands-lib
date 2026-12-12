import Langlands.Covering.KazhdanPatterson.KPRankTwoAdelicCoverData
import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerCoefficient
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexTranslate

/-! # The Jacquet integral on a split complex cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory NumberField KTheory
open Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection)
open GeneralLinear (permutation transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u v w

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "w₀" => permutation 2 ℂ Fin.revPerm
local notation "N" => transvectionUnit (0 : Fin 2) 1 (by decide)

section SplitCover

variable {A : Type u} [Group A] {E : Type v} [Group E]
  {L : Type w} [Field L]

/-- In product coordinates, the section on the cover is the genuine character times
the section on the linear group. -/
def kpRankTwoGaussComplexCoverSection (j : E ≃* A × G)
    (ε : A →* ℂˣ) (F : G → ℂ) (g : E) : ℂ :=
  (ε (j g).1 : ℂ) * F (j g).2

/-- The phase in the scalar complex coordinate, with the sign from the Whittaker
coefficient. The unit `a` accounts for a right diagonal translate. -/
def kpRankTwoGaussComplexPhase (e : L ≃+* ℂ) (ψ : AddChar L Circle)
    (a : ℂˣ) (x : ℂ) : ℂ :=
  (ψ (-e.symm ((a : ℂ) * x)) : ℂ)

theorem kpRankTwoGaussComplexPhase_zero
    (e : L ≃+* ℂ) (ψ : AddChar L Circle) (a : ℂˣ) :
    kpRankTwoGaussComplexPhase e ψ a 0 = 1 := by
  simp [kpRankTwoGaussComplexPhase]

theorem continuous_kpRankTwoGaussComplexPhase [TopologicalSpace L] [ContinuousNeg L]
    (e : L ≃+* ℂ) (he : Continuous e.symm) (ψ : AddChar L Circle)
    (hψ : Continuous ψ) (a : ℂˣ) :
    Continuous (kpRankTwoGaussComplexPhase e ψ a) :=
  continuous_subtype_val.comp (hψ.comp (he.comp (continuous_const.mul continuous_id)).neg)

/-- After separating the two genuine scalars, the Jacquet integral on the cover
is the scalar translated integral. The local measure is the transport of `μ`
along the inverse completion isomorphism. -/
theorem kpRankTwoGaussComplexCoverJacquetIntegral_translate [MeasurableSpace L]
    (j : E ≃* A × G) (ε : A →* ℂˣ)
    (e : L ≃+* ℂ) (he : MeasurableEmbedding e.symm)
    (ψ : AddChar L Circle) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (u : Multiplicative L →* E) (η w h : E)
    {χ : ℕ → ℂˣ → ℂ} {F : G → ℂ} (hF : F ∈ principalSeries ℂ 2 χ)
    (d : Fin 2 → ℂˣ) (a : ℂˣ)
    (hu : ∀ x : L, j (u (Multiplicative.ofAdd x)) = (1, N (e x)))
    (hw : j w = (1, w₀)) (hη : (j η).2 = diagonalUnits d)
    (hh : (j h).2 = diagonalUnits (![a, 1] : Fin 2 → ℂˣ)) :
    kpRankTwoWhittakerLocalJacquetIntegral u ψ (μ.map e.symm)
        (kpRankTwoGaussComplexCoverSection j ε F) η w h =
      ((ε (j η).1 : ℂ) * principalSeriesCharacter ℂ 2 χ d) *
        (((ε (j h).1 : ℂ) * principalSeriesCharacter ℂ 2 χ ![1, a]) *
          ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
        kpRankTwoGaussComplexJacquetIntegral μ (kpRankTwoGaussComplexPhase e ψ a) F := by
  let c : ℂ := (ε (j η).1 : ℂ) * (ε (j h).1 : ℂ)
  let f (z : ℂ) := (ψ (-e.symm z) : ℂ) *
    F (diagonalUnits d * w₀ * N z * diagonalUnits (![a, 1] : Fin 2 → ℂˣ))
  have hpoint (x : L) :
      (ψ (-x) : ℂ) * kpRankTwoGaussComplexCoverSection j ε F (η * w *
        u (Multiplicative.ofAdd x) * h) = c * f (e x) := by
    simp only [kpRankTwoGaussComplexCoverSection, map_mul, hw, hu, Prod.fst_mul,
      Prod.snd_mul, mul_one, hη, hh, Units.val_mul, e.symm_apply_apply, c, f]
    ring
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  calc
    _ = ∫ x, c * f (e x) ∂(μ.map e.symm) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = c * ∫ z, f z ∂μ := by
      rw [he.integral_map, ← integral_const_mul]
      simp only [e.apply_symm_apply]
    _ = _ := by
      rw [show (∫ z, f z ∂μ) = _ from
        kpRankTwoGaussComplexJacquetIntegral_translate μ (fun z => (ψ (-e.symm z) : ℂ)) hF d a]
      unfold c kpRankTwoGaussComplexPhase
      ring

end SplitCover

namespace KPRankTwoAdelicCoverData

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {p : InfinitePlace K} (hp : p.IsComplex)

/-- The complex factor of the arithmetic cover in product coordinates, keeping its
original coefficient group. -/
def gaussComplexCoverEquiv :
    (C.datum.localCocycle (.inr p)).Extension ≃* rootsOfUnity n K × G :=
  let hρ : C.ρ (.inr p) = 1 := kpComplexPlaceKernelCharacter K n hζ p 2 hp
    (C.hc (.inr p)) (C.ρ (.inr p)) _ (Or.inr rfl) (C.hcoeff (.inr p))
  (WeilHilbertSymbol.kpComplexPlaceCoverEquiv hζ hp 0 C.hc C.ρ C.hJ C.split
    C.split_right hρ).trans (MulEquiv.prodCongr (MulEquiv.refl _) (kpComplexPlaceLinearEquiv hp 2))

theorem gaussComplexCoverEquiv_inl (b : rootsOfUnity n K) :
    C.gaussComplexCoverEquiv hp (inl _ b) = (b, 1) := by
  rw [gaussComplexCoverEquiv, MulEquiv.trans_apply, WeilHilbertSymbol.kpComplexPlaceCoverEquiv_inl]
  exact Prod.ext rfl (map_one (kpComplexPlaceLinearEquiv hp 2))

theorem gaussComplexCoverEquiv_snd (g : (C.datum.localCocycle (.inr p)).Extension) :
    (C.gaussComplexCoverEquiv hp g).2 =
      kpComplexPlaceLinearEquiv hp 2 (projection (C.datum.localCocycle (.inr p)) g) :=
  rfl

end KPRankTwoAdelicCoverData

end Langlands.KazhdanPatterson
