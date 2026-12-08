import Langlands.Covering.GenuineArchimedeanChartLift
import Langlands.Covering.GenuineBorelRightTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarCompactSmooth
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneIwasawa
import Mathlib.Analysis.Convex.Contractible

/-! # The lifted complex polar Iwasawa chart -/

noncomputable section

open Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Archimedean
open Langlands.Global
open Langlands.Global.RankinSelbergGlobal (complexPlaceGL)
open Langlands.Covering.GenuineAutomorphic
open Langlands.KazhdanPatterson (glCoordinateEmbedding)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin n)

local notation "coords" => archimedeanGLCoordinates K n
local notation "G∞" => ArchimedeanGL K n
local notation "include∞" => AdelicGL.ofInfinite K n
local notation "radiusStrip" => Set.prod (Ioo (-1 : ℝ) 1) (univ : Set ℝ)

/-- Insertion of the rank-two block at a single complex place of the adelic group. -/
def complexPlaceRankOne : Langlands.GeneralLinear 2 ℂ →* AdelicGL K n :=
  (include∞).toMonoidHom.comp
    ((coords).symm.toMonoidHom.comp ((complexPlaceGL K n w).comp (glCoordinateEmbedding e)))

/-- The archimedean polar chart with the unitary sign of the permutation. -/
def complexPlaceSignedPolarCompact (x : ℝ × ℝ) : G∞ :=
  complexPlaceGL K n w (glCoordinateEmbedding e chartSign) * complexPlacePolarCompact w e x

theorem continuous_complexPlaceSignedPolarCompact :
    Continuous (complexPlaceSignedPolarCompact w e) :=
  continuous_const.mul (continuous_complexPlacePolarCompact w e)

theorem contMDiffOn_complexPlaceSignedPolarCompact :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ArchimedeanMatrix K n) ∞
      (complexPlaceSignedPolarCompact w e) radiusStrip :=
  contMDiffOn_const.mul (contMDiffOn_complexPlacePolarCompact w e)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K n}

/-- Given continuous lifts of the noncompact chart, positive diagonal and unipotent
factors, lift the signed polar chart so the factorization holds on the positive
radial half-plane. -/
theorem exists_complexPlacePolarIwasawaLift (hp : IsCoveringMap p)
    {W D N : C(ℂ, E)}
    (hW : ∀ z, p (W z) = complexPlaceRankOne w e (ComplexGLTwoNoncompact.wn z))
    (hD : ∀ z, p (D z) = complexPlaceRankOne w e (chartDiagonal z))
    (hN : ∀ z, p (N z) = complexPlaceRankOne w e (chartTransvection z)) :
    ∃ L : C(ℝ × ℝ, E),
      (∀ x, p (L x) = include∞ ((coords).symm (complexPlaceSignedPolarCompact w e x))) ∧
      ∀ r θ : ℝ, 0 < r →
        W (Complex.polarCoord.symm (r, θ)) =
          D (Complex.polarCoord.symm (r, θ)) *
            (N (Complex.polarCoord.symm (r, θ)) * L (radialParameter r, θ)) := by
  let Z : ℝ × ℝ → ℂ := Complex.polarCoord.symm
  let T (x : ℝ × ℝ) := (radialParameter x.1, x.2)
  let V (x : ℝ × ℝ) := (N (Z x))⁻¹ * ((D (Z x))⁻¹ * W (Z x))
  let A : C(ℝ × ℝ, G∞) :=
    ⟨complexPlaceSignedPolarCompact w e, continuous_complexPlaceSignedPolarCompact w e⟩
  have hV : ∀ x : ℝ × ℝ, 0 < x.1 → p (V x) = include∞ ((coords).symm (A (T x))) := by
    intro x hx
    simp only [V, map_mul, map_inv, hW, hD, hN]
    rw [wn_eq_iwasawa, map_mul, map_mul, inv_mul_cancel_left, inv_mul_cancel_left]
    have hpolar : ComplexUnitary.chartCompact (Z x) = polarCompact (T x) := by
      rcases x with ⟨r, θ⟩
      exact chartCompact_polar hx
    rw [hpolar]
    simp only [complexPlaceRankOne, MonoidHom.comp_apply, map_mul]
    change _ = include∞ ((coords).symm
      (complexPlaceGL K n w (glCoordinateEmbedding e chartSign) *
        complexPlacePolarCompact w e (T x)))
    rw [map_mul, map_mul]
    rfl
  let x₀ : ℝ × ℝ := (1, 0)
  let L := archimedeanChartLift hp A (T x₀) (V x₀) (hV x₀ zero_lt_one)
  have hL : ∀ x, p (L x) = include∞ ((coords).symm (A x)) :=
    projection_archimedeanChartLift hp A (T x₀) (V x₀) (hV x₀ zero_lt_one)
  have hZ : Continuous Z :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have hVc : Continuous V :=
    ((N.continuous.comp hZ).inv).mul (((D.continuous.comp hZ).inv).mul (W.continuous.comp hZ))
  have hR : Continuous (fun r : ℝ => Real.sqrt (1 + r ^ 2)) := by fun_prop
  have hTc : Continuous T :=
    ((hR.inv₀ (fun r => (Real.sqrt_pos.2 (by positivity)).ne')).comp continuous_fst).prodMk
      continuous_snd
  have hU : IsPreconnected (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioi (𝕜 := ℝ) 0).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).isPreconnected
  have hEq : EqOn V (L ∘ T) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    apply hp.eqOn_of_comp_eqOn hU hVc.continuousOn (L.continuous.comp hTc).continuousOn
      (a := x₀)
    · intro x hx
      exact (hV x hx.1).trans (hL (T x)).symm
    · simp [x₀]
    · exact (archimedeanChartLift_basepoint hp A (T x₀) (V x₀) (hV x₀ zero_lt_one)).symm
  refine ⟨L, hL, fun r θ hr => ?_⟩
  have heq : V (r, θ) = L (radialParameter r, θ) := hEq (show (r, θ) ∈ _ from ⟨hr, mem_univ _⟩)
  rw [← heq]
  simp [V, Z]

/-- A smooth section evaluated on the lifted chart, with fixed left and right
translations, gives a smooth amplitude near the endpoint `t = 0`. -/
theorem contDiffOn_complexPlacePolarLift_amplitude
    (L : C(ℝ × ℝ, E))
    (hL : ∀ x, p (L x) = include∞ ((coords).symm (complexPlaceSignedPolarCompact w e x)))
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ) (a b : E) :
    ContDiffOn ℝ ∞ (fun x => φ (a * L x * b)) radiusStrip :=
  (hφ.rightTranslation b).contDiffOn_comp_archimedeanLift (isOpen_Ioo.prod isOpen_univ)
    (contMDiffOn_complexPlaceSignedPolarCompact w e) L.continuous.continuousOn (fun x _ => hL x) a

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
