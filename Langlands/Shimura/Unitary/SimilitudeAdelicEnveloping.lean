import Langlands.Shimura.Unitary.SimilitudeAdelicLieAlgebra
import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions
import Langlands.Automorphic.GroupSchemeInvariantForms
import Langlands.Automorphic.GroupSchemeInfiniteTranslation
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Enveloping algebras of the Harris similitude group at infinity

Let `D` be central simple algebra data with Harris signature charts `C`, and assume that the
similitude group scheme `D.rationalGroupScheme` is smooth of relative dimension `d` over `ℚ`.
The module compares the action of `U(𝔤_ℂ)` on smooth functions on `GG(ℝ) × GG(𝔸_f)`
(`CentralSimpleUnitaryData.envelopingAction`) with the action of the complex enveloping algebra of
Mathlib's Lie algebra of `GG(𝔸_{ℚ,∞})` on plot-smooth functions
(`InfiniteAdelicGroupPoints.plotSmoothEnvelopingAction`).

* `contMDiff_comp_of_isSmoothReal`: a smooth function on `GG(ℝ)` pulls back to a smooth function
  on the manifold `GG(𝔸_{ℚ,∞})`.
* `adelicSlice hsmooth y`: the slice at `y ∈ GG(𝔸_f)` of a smooth function on
  `GG(ℝ) × GG(𝔸_f)`, pulled back to `GG(𝔸_{ℚ,∞})`.
* `complexAdelicLieEquiv`, `envelopingEquiv`, `centerEquiv`: the complexification of
  `adelicLieEquiv` and the induced isomorphisms of enveloping algebras and of their centres.
* `adelicSlice_envelopingAction`, `adelicSlice_centerAction`: slicing intertwines the two
  enveloping actions.
* `isCenterFinite_iff_adelicSlice`: `Z(𝔤_ℂ)`-finiteness of a smooth function is the existence of
  one ideal of finite codimension of the centre of the adelic enveloping algebra annihilating all
  its slices.

See `SimilitudeAdelicEnveloping.md`.
-/

noncomputable section

open scoped Classical TensorProduct ContDiff Topology Manifold CategoryTheory.MonObj
open Set NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.Geometry.Manifold
open Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### Smooth functions on `GG(ℝ)` are smooth on `GG(𝔸_{ℚ,∞})` -/

omit [IsScalarTower E K A] in
/-- **Smooth functions pull back to smooth functions.** A function on `GG(ℝ)` that is smooth in
linear coordinates of `ℝ ⊗_ℚ A` is, composed with `GG(𝔸_{ℚ,∞}) ≅ GG(ℝ)`, an infinitely
differentiable function on the manifold `GG(𝔸_{ℚ,∞})`. -/
theorem contMDiff_comp_of_isSmoothReal
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothReal f) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞
      (fun x => f (D.infiniteAdelicPointsContinuousEquiv x)) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let e := D.infiniteAdelicPointsContinuousEquiv
  let c := (Algebra.TensorProduct.basis ℝ D.rationalBasis).equivFun
  have hv : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞ (fun x => c (e x).realElement) := by
    have h : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞
        (fun x i => D.rationalInvolution.similitudeValues D.rationalBasis (e x) (.unit i)) :=
      contMDiff_pi_module_iff.mpr fun i => D.contMDiff_similitudeValues hsmooth (.unit i)
    convert h using 1
    funext x
    funext i
    rw [Module.Basis.equivFun_apply]
    rfl
  intro x₀
  obtain ⟨Ω, F, hΩ, h0, hF, hfF⟩ := hf _ c (e x₀)
  have hopen : IsOpen {x | c (e x).realElement ∈ Ω} := hΩ.preimage hv.continuous
  have hev : (fun x => f (e x)) =ᶠ[𝓝 x₀] fun x => F (c (e x).realElement) := by
    filter_upwards [hopen.mem_nhds h0] with x hx
    exact hfF (e x) hx
  have hFx : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) 𝓘(ℝ, ℂ) ∞ F
      (c (e x₀).realElement) :=
    (hF.contDiffAt (hΩ.mem_nhds h0)).contMDiffAt
  exact (hFx.comp x₀ (hv x₀)).congr_of_eventuallyEq hev

/-! ### Slices -/

omit [IsScalarTower E K A] in
theorem isPlotSmooth_slice (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (φ : D.smoothFunctions) (y : D.rationalInvolution.FiniteAdelicPoints) :
    (fun x => (φ : D.AdelicPoints → ℂ) (D.infiniteAdelicPointsContinuousEquiv x, y)) ∈
      InfinitePlotSmoothFunctions ℚ D.rationalGroupScheme :=
  (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff ℚ D.rationalGroupScheme hsmooth _).mpr
    (D.contMDiff_comp_of_isSmoothReal hsmooth (smoothFunctions_isSmoothReal φ y))

/-- **The adelic slice** at `y ∈ GG(𝔸_f)` of a smooth function `φ` on `GG(ℝ) × GG(𝔸_f)`: the
plot-smooth function `x ↦ φ(x, y)` on `GG(𝔸_{ℚ,∞}) ≅ GG(ℝ)`. -/
def adelicSlice (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (y : D.rationalInvolution.FiniteAdelicPoints) :
    D.smoothFunctions →ₗ[ℂ] InfinitePlotSmoothFunctions ℚ D.rationalGroupScheme where
  toFun φ := ⟨fun x => (φ : D.AdelicPoints → ℂ) (D.infiniteAdelicPointsContinuousEquiv x, y),
    D.isPlotSmooth_slice hsmooth φ y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower E K A] in
@[simp] theorem adelicSlice_apply_coe
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (y : D.rationalInvolution.FiniteAdelicPoints) (φ : D.smoothFunctions)
    (x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    (D.adelicSlice hsmooth y φ).val x =
      (φ : D.AdelicPoints → ℂ) (D.infiniteAdelicPointsContinuousEquiv x, y) :=
  rfl

omit [IsScalarTower E K A] in
/-- A smooth function vanishes when all its adelic slices vanish. -/
theorem eq_zero_of_adelicSlice (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    {φ : D.smoothFunctions} (h : ∀ y, D.adelicSlice hsmooth y φ = 0) : φ = 0 := by
  apply Subtype.ext
  funext p
  have hp := congrArg (fun ψ => ψ.val (D.infiniteAdelicPointsContinuousEquiv.symm p.1))
    (h p.2)
  simp only [adelicSlice_apply_coe, ContinuousMulEquiv.apply_symm_apply] at hp
  exact hp

/-- **Right derivatives and slices.** The slice of the right derivative `R_X φ` is the
derivative of the slice along `adelicLieVector X`. -/
theorem adelicSlice_smoothDerivative
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (y : D.rationalInvolution.FiniteAdelicPoints) (X : D.realLieAlgebra) (φ : D.smoothFunctions) :
    D.adelicSlice hsmooth y (D.smoothDerivative C X φ) =
      InfiniteAdelicGroupPoints.plotSmoothDifferential ℚ D.rationalGroupScheme hsmooth
        (D.adelicLieVector C hsmooth X) (D.adelicSlice hsmooth y φ) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  let e := D.infiniteAdelicPointsContinuousEquiv
  apply Subtype.ext
  funext a
  have hf := (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff ℚ D.rationalGroupScheme hsmooth
    (fun x => (φ : D.AdelicPoints → ℂ) (e x, y))).mp (D.isPlotSmooth_slice hsmooth φ y)
  have h := D.rightDerivative_comp_symm C hsmooth X hf (e a)
  have hfun : (fun x => (fun x => (φ : D.AdelicPoints → ℂ) (e x, y)) (e.symm x)) =
      fun x => (φ : D.AdelicPoints → ℂ) (x, y) :=
    funext fun x => by simp only [ContinuousMulEquiv.apply_symm_apply]
  rw [hfun, ContinuousMulEquiv.symm_apply_apply] at h
  exact h

/-! ### The complexified Lie algebra and the enveloping algebras -/

/-- The complexification `𝔤_ℂ ≃ ℂ ⊗_ℝ Lie(GG(𝔸_{ℚ,∞}))` of `adelicLieEquiv`. -/
def complexAdelicLieEquiv (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    D.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] GroupLieAlgebra
      𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  { Langlands.Algebra.ComplexLieExtension.extendLieHom (D.adelicLieEquiv C hsmooth).toLieHom with
    invFun := Langlands.Algebra.ComplexLieExtension.extendLieHom
      (D.adelicLieEquiv C hsmooth).symm.toLieHom
    left_inv := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul z X =>
        change z ⊗ₜ[ℝ] (D.adelicLieEquiv C hsmooth).symm (D.adelicLieEquiv C hsmooth X) = _
        rw [LieEquiv.symm_apply_apply]
      | add x y hx hy =>
        change Langlands.Algebra.ComplexLieExtension.extendLieHom
          (D.adelicLieEquiv C hsmooth).symm.toLieHom
          (Langlands.Algebra.ComplexLieExtension.extendLieHom
            (D.adelicLieEquiv C hsmooth).toLieHom (x + y)) = x + y
        rw [_root_.map_add, _root_.map_add]
        exact congrArg₂ (· + ·) hx hy
    right_inv := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul z X =>
        change z ⊗ₜ[ℝ] (D.adelicLieEquiv C hsmooth) ((D.adelicLieEquiv C hsmooth).symm X) = _
        rw [LieEquiv.apply_symm_apply]
      | add x y hx hy =>
        change Langlands.Algebra.ComplexLieExtension.extendLieHom
          (D.adelicLieEquiv C hsmooth).toLieHom
          (Langlands.Algebra.ComplexLieExtension.extendLieHom
            (D.adelicLieEquiv C hsmooth).symm.toLieHom (x + y)) = x + y
        rw [_root_.map_add, _root_.map_add]
        exact congrArg₂ (· + ·) hx hy }

theorem complexAdelicLieEquiv_tmul
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (z : ℂ)
    (X : D.realLieAlgebra) :
    D.complexAdelicLieEquiv C hsmooth (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] D.adelicLieVector C hsmooth X :=
  rfl

/-- **The enveloping algebras agree.** The isomorphism `U(𝔤_ℂ) ≃ U(ℂ ⊗_ℝ Lie(GG(𝔸_{ℚ,∞})))`
induced by `complexAdelicLieEquiv`. -/
def envelopingEquiv (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    D.EnvelopingAlgebra ≃ₐ[ℂ] AdelicEnvelopingAlgebra ℚ D.rationalGroupScheme hsmooth :=
  letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  AlgEquiv.ofAlgHom
    (UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp
      (D.complexAdelicLieEquiv C hsmooth).toLieHom))
    (UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp
      (D.complexAdelicLieEquiv C hsmooth).symm.toLieHom))
    (UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => by
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        UniversalEnvelopingAlgebra.lift_ι_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply,
        AlgHom.coe_id, id_eq]))
    (UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => by
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        UniversalEnvelopingAlgebra.lift_ι_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply,
        AlgHom.coe_id, id_eq]))

theorem envelopingEquiv_ι (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (x : D.complexLieAlgebra) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    D.envelopingEquiv C hsmooth (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (D.complexAdelicLieEquiv C hsmooth x) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  change UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp
    (D.complexAdelicLieEquiv C hsmooth).toLieHom) (UniversalEnvelopingAlgebra.ι ℂ x) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- `envelopingEquiv` matches the centres. -/
theorem envelopingEquiv_mem_center_iff
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (u : D.EnvelopingAlgebra) :
    D.envelopingEquiv C hsmooth u ∈ AdelicEnvelopingCenter ℚ D.rationalGroupScheme hsmooth ↔
      u ∈ D.EnvelopingCenter := by
  let Θ := D.envelopingEquiv C hsmooth
  simp only [Subalgebra.mem_center_iff]
  constructor
  · intro h g
    apply Θ.injective
    rw [_root_.map_mul, _root_.map_mul]
    exact h (Θ g)
  · intro h g
    rw [← Θ.apply_symm_apply g, ← _root_.map_mul, ← _root_.map_mul, h]

/-- **The centres agree.** The restriction of `envelopingEquiv` to the centres
`Z(𝔤_ℂ) ≃ Z(ℂ ⊗_ℝ Lie(GG(𝔸_{ℚ,∞})))`. -/
def centerEquiv (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    D.EnvelopingCenter ≃ₐ[ℂ] AdelicEnvelopingCenter ℚ D.rationalGroupScheme hsmooth where
  toFun z := ⟨D.envelopingEquiv C hsmooth (z : D.EnvelopingAlgebra),
    (D.envelopingEquiv_mem_center_iff C hsmooth z).mpr z.2⟩
  invFun w := ⟨(D.envelopingEquiv C hsmooth).symm
      (w : AdelicEnvelopingAlgebra ℚ D.rationalGroupScheme hsmooth), by
    rw [← D.envelopingEquiv_mem_center_iff C hsmooth, AlgEquiv.apply_symm_apply]
    exact w.2⟩
  left_inv z := Subtype.ext ((D.envelopingEquiv C hsmooth).symm_apply_apply
    (z : D.EnvelopingAlgebra))
  right_inv w := Subtype.ext ((D.envelopingEquiv C hsmooth).apply_symm_apply
    (w : AdelicEnvelopingAlgebra ℚ D.rationalGroupScheme hsmooth))
  map_mul' z w := Subtype.ext (_root_.map_mul (D.envelopingEquiv C hsmooth)
    (z : D.EnvelopingAlgebra) w)
  map_add' z w := Subtype.ext (_root_.map_add (D.envelopingEquiv C hsmooth)
    (z : D.EnvelopingAlgebra) w)
  commutes' r := Subtype.ext ((D.envelopingEquiv C hsmooth).commutes r)

theorem coe_centerEquiv (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (z : D.EnvelopingCenter) :
    (D.centerEquiv C hsmooth z : AdelicEnvelopingAlgebra ℚ D.rationalGroupScheme hsmooth) =
      D.envelopingEquiv C hsmooth (z : D.EnvelopingAlgebra) :=
  rfl

/-! ### Intertwining -/

/-- Slicing intertwines the action of `𝔤_ℂ`. -/
theorem adelicSlice_smoothLie
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    (y : D.rationalInvolution.FiniteAdelicPoints) (x : D.complexLieAlgebra)
    (φ : D.smoothFunctions) :
    D.adelicSlice hsmooth y (D.smoothLie C x φ) =
      InfiniteAdelicGroupPoints.complexPlotSmoothLieAction ℚ D.rationalGroupScheme hsmooth hcalc
        (D.complexAdelicLieEquiv C hsmooth x) (D.adelicSlice hsmooth y φ) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [smoothLie_tmul, complexAdelicLieEquiv_tmul,
      InfiniteAdelicGroupPoints.complexPlotSmoothLieAction_tmul, LinearMap.smul_apply,
      LinearMap.smul_apply, _root_.map_smul, adelicSlice_smoothDerivative]
  | add x x' hx hx' =>
    rw [_root_.map_add, LinearMap.add_apply, _root_.map_add, hx, hx', _root_.map_add,
      _root_.map_add, LinearMap.add_apply]

/-- **Slicing intertwines the enveloping actions.** For `u ∈ U(𝔤_ℂ)`, the slice of `u · φ` is
`envelopingEquiv u` applied to the slice of `φ`. -/
theorem adelicSlice_envelopingAction
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    (y : D.rationalInvolution.FiniteAdelicPoints) (u : D.EnvelopingAlgebra)
    (φ : D.smoothFunctions) :
    D.adelicSlice hsmooth y (D.envelopingAction C u φ) =
      InfiniteAdelicGroupPoints.plotSmoothEnvelopingAction ℚ D.rationalGroupScheme hsmooth hcalc
        (D.envelopingEquiv C hsmooth u) (D.adelicSlice hsmooth y φ) := by
  revert φ
  refine Langlands.Archimedean.InfinitesimalCharacter.envInduction ?_ ?_ ?_ ?_ u
  · intro r φ
    rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, _root_.map_smul]
  · intro x φ
    rw [envelopingAction_ι, envelopingEquiv_ι,
      InfiniteAdelicGroupPoints.plotSmoothEnvelopingAction_generator]
    exact D.adelicSlice_smoothLie C hsmooth hcalc y x φ
  · intro a b ha hb φ
    rw [_root_.map_mul, Module.End.mul_apply, ha, hb, _root_.map_mul, _root_.map_mul,
      Module.End.mul_apply]
  · intro a b ha hb φ
    rw [_root_.map_add, LinearMap.add_apply, _root_.map_add, ha, hb, _root_.map_add,
      _root_.map_add, LinearMap.add_apply]

/-- Slicing intertwines the actions of the centres. -/
theorem adelicSlice_centerAction
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    (y : D.rationalInvolution.FiniteAdelicPoints) (z : D.EnvelopingCenter)
    (φ : D.smoothFunctions) :
    D.adelicSlice hsmooth y (D.centerAction C z φ) =
      InfiniteAdelicGroupPoints.plotSmoothCenterAction ℚ D.rationalGroupScheme hsmooth hcalc
        (D.centerEquiv C hsmooth z) (D.adelicSlice hsmooth y φ) :=
  D.adelicSlice_envelopingAction C hsmooth hcalc y z φ

/-! ### `Z(𝔤_ℂ)`-finiteness -/

/-- Comapping an ideal of finite codimension along an isomorphism of algebras gives an ideal
of finite codimension. -/
theorem finite_quotient_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] (θ : R ≃ₐ[ℂ] S) (J : Ideal S)
    (hJ : Module.Finite ℂ (S ⧸ J.restrictScalars ℂ)) :
    Module.Finite ℂ (R ⧸ (J.comap θ).restrictScalars ℂ) := by
  have hmap : ((J.comap θ).restrictScalars ℂ).map (θ.toLinearEquiv : R →ₗ[ℂ] S) =
      J.restrictScalars ℂ := by
    ext s
    rw [Submodule.mem_map_equiv, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
      Ideal.mem_comap]
    change θ (θ.symm s) ∈ J ↔ s ∈ J
    rw [AlgEquiv.apply_symm_apply]
  exact Module.Finite.equiv
    (Submodule.Quotient.equiv _ _ θ.toLinearEquiv hmap).symm

/-- **`Z(𝔤_ℂ)`-finiteness through slices.** A smooth function on `GG(ℝ) × GG(𝔸_f)` is
`Z(𝔤_ℂ)`-finite exactly when one ideal of finite codimension of the centre of the adelic
enveloping algebra annihilates all its adelic slices. -/
theorem isCenterFinite_iff_adelicSlice
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    (φ : D.smoothFunctions) :
    D.IsCenterFinite C φ ↔
      ∃ J : Ideal (AdelicEnvelopingCenter ℚ D.rationalGroupScheme hsmooth),
        Module.Finite ℂ (AdelicEnvelopingCenter ℚ D.rationalGroupScheme hsmooth ⧸
          J.restrictScalars ℂ) ∧
        ∀ z ∈ J, ∀ y : D.rationalInvolution.FiniteAdelicPoints,
          InfiniteAdelicGroupPoints.plotSmoothCenterAction ℚ D.rationalGroupScheme hsmooth hcalc
            z (D.adelicSlice hsmooth y φ) = 0 := by
  rw [isCenterFinite_iff_exists_ideal]
  constructor
  · rintro ⟨J, hJ, h⟩
    refine ⟨J.comap (D.centerEquiv C hsmooth).symm,
      finite_quotient_comap (D.centerEquiv C hsmooth).symm J hJ, fun z hz y => ?_⟩
    have hz' : (D.centerEquiv C hsmooth).symm z ∈ J := hz
    have h' := D.adelicSlice_centerAction C hsmooth hcalc y ((D.centerEquiv C hsmooth).symm z) φ
    rw [h _ hz', _root_.map_zero, AlgEquiv.apply_symm_apply] at h'
    exact h'.symm
  · rintro ⟨J, hJ, h⟩
    refine ⟨J.comap (D.centerEquiv C hsmooth), finite_quotient_comap _ J hJ, fun z hz => ?_⟩
    apply D.eq_zero_of_adelicSlice hsmooth
    intro y
    rw [adelicSlice_centerAction]
    exact h _ hz y

end Langlands.Shimura.CentralSimpleUnitaryData
