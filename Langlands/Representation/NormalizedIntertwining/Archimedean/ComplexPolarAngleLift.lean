import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarIwasawaLift

/-! # A smooth angle parametrization of the complex compact polar lift -/

noncomputable section

open Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Archimedean.GLTwoKFinite (kU)
open Langlands.Archimedean.GLTwoModel (bottomMat nrm)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Global.RankinSelbergGlobal (complexPlaceGL)
open Langlands.KazhdanPatterson (contMDiff_glCoordinateEmbedding glCoordinateEmbedding)

private def angleRow (x : ℝ × ℝ) : Fin 2 → ℂ :=
  ![(Real.sin x.1 : ℂ), (Real.cos x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)]

private theorem nrm_angleRow (x : ℝ × ℝ) : nrm (angleRow x) = 1 := by
  change ‖(Real.sin x.1 : ℂ)‖ ^ 2 +
    ‖(Real.cos x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)‖ ^ 2 = 1
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

/-- The unitary compact polar matrix written with an angle as its first coordinate. -/
def polarAngleCompact (x : ℝ × ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  kU (angleRow x) (nrm_angleRow x)

@[simp]
theorem polarAngleCompact_arcsin (t θ : ℝ) :
    polarAngleCompact (Real.arcsin t, θ) = polarCompact (t, θ) := rfl

local notation "CM" => Matrix (Fin 2) (Fin 2) ℂ

private theorem contDiff_polarAngleCompact_val :
    ContDiff ℝ ∞ (fun x => (polarAngleCompact x : CM)) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (Real.sin x.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
  have hc : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => (Real.cos x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  have hsc := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hs).neg
  have hcc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hc
  have h : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun x => (polarAngleCompact x : CM) i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hcc
    · exact hsc
    · exact hs
    · exact hc
  let e : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] CM := Matrix.ofLinearEquiv ℝ
  exact e.toLinearMap.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j)

private theorem contMDiff_polarAngleCompact_toUnits :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, CM) ∞ (fun x => Unitary.toUnits (polarAngleCompact x)) := by
  let h := Units.isOpenEmbedding_val (R := CM)
  have he := (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, CM)) (n := ∞) h).comp
    (contDiff_polarAngleCompact_val.contMDiff.contMDiffOn (s := (univ : Set (ℝ × ℝ))))
    (show MapsTo (fun x => (polarAngleCompact x : CM)) univ
      (range (Units.val : CMˣ → CM)) from fun x _ => ⟨Unitary.toUnits (polarAngleCompact x), rfl⟩)
  apply contMDiffOn_univ.mp
  apply he.congr
  intro x _
  exact (h.toOpenPartialHomeomorph_left_inv (f := Units.val)
    (x := Unitary.toUnits (polarAngleCompact x))).symm

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)

local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

/-- The signed compact chart at a complex place in smooth angle coordinates. -/
def complexPlaceSignedPolarAngleCompact (x : ℝ × ℝ) : G∞ :=
  complexPlaceGL K r w (glCoordinateEmbedding e chartSign) *
    complexPlaceGL K r w (glCoordinateEmbedding e (Unitary.toUnits (polarAngleCompact x)))

theorem contMDiff_complexPlaceSignedPolarAngleCompact :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
      (complexPlaceSignedPolarAngleCompact w e) :=
  contMDiff_const.mul (((contMDiff_complexPlaceGL w).comp
    (contMDiff_glCoordinateEmbedding e)).comp contMDiff_polarAngleCompact_toUnits)

omit [NumberField K] in
@[simp]
theorem complexPlaceSignedPolarAngleCompact_arcsin (t θ : ℝ) :
    complexPlaceSignedPolarAngleCompact w e (Real.arcsin t, θ) =
      complexPlaceSignedPolarCompact w e (t, θ) := by
  simp [complexPlaceSignedPolarAngleCompact, complexPlaceSignedPolarCompact, complexPlacePolarCompact]

variable {E : Type*} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}

/-- A lift in polar coordinates is the pullback of a lift of the globally
smooth angle chart. This also applies at the radial endpoint `t = 1`. -/
theorem exists_complexPlacePolarAngleLift (hp : IsCoveringMap p) (L : C(ℝ × ℝ, E))
    (hL : ∀ x, p (L x) = include∞ ((coords).symm (complexPlaceSignedPolarCompact w e x))) :
    ∃ B : C(ℝ × ℝ, E),
      (∀ x, p (B x) = include∞ ((coords).symm (complexPlaceSignedPolarAngleCompact w e x))) ∧
      ∀ x : ℝ × ℝ, B (Real.arcsin x.1, x.2) = L x := by
  let b : C(ℝ × ℝ, G∞) :=
    ⟨complexPlaceSignedPolarAngleCompact w e, (contMDiff_complexPlaceSignedPolarAngleCompact w e).continuous⟩
  let T (x : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin x.1, x.2)
  have hT : Continuous T := (Real.continuous_arcsin.comp continuous_fst).prodMk continuous_snd
  have hproj (x : ℝ × ℝ) : p (L x) = include∞ ((coords).symm (b (T x))) := by
    change p (L x) = include∞ ((coords).symm
      (complexPlaceSignedPolarAngleCompact w e (Real.arcsin x.1, x.2)))
    rw [complexPlaceSignedPolarAngleCompact_arcsin, hL]
  let B := archimedeanChartLift hp b (T (0, 0)) (L (0, 0)) (hproj (0, 0))
  have hB := projection_archimedeanChartLift hp b (T (0, 0)) (L (0, 0)) (hproj (0, 0))
  refine ⟨B, hB, fun x => ?_⟩
  have he : EqOn (B ∘ T) L univ := by
    apply hp.eqOn_of_comp_eqOn isPreconnected_univ (B.continuous.comp hT).continuousOn
      L.continuous.continuousOn (a := (0, 0))
    · intro y _
      exact (hB (T y)).trans (hproj y).symm
    · exact mem_univ _
    · exact archimedeanChartLift_basepoint hp b (T (0, 0)) (L (0, 0)) (hproj (0, 0))
  exact he (mem_univ x)

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
