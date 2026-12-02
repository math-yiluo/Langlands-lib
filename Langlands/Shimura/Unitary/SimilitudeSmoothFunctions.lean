import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth functions on the real points of a similitude group and their right derivatives

For an involution `σ` of a `ℚ`-algebra `A`, a real point `g = (x, c)` of its similitude group
has the algebra coordinate `x ∈ ℝ ⊗_ℚ A`; when the scalar map `ℝ → ℝ ⊗_ℚ A` is injective,
`c = x x*` is determined by `x`, and `g ↦ x` embeds `σ.Points ℝ` in `ℝ ⊗_ℚ A`. A function
`f : σ.Points ℝ → ℂ` is smooth in finite real linear coordinates `c : ℝ ⊗_ℚ A ≃ ℝ^d`
(`AlgebraInvolution.IsSmoothIn`) when near every point it agrees with a `C^∞` function of `c(x)`,
defined on an open set of `ℝ^d`; `AlgebraInvolution.IsSmoothReal` asks this for every such
system. It is meant for finite-dimensional `A`, where it agrees with smoothness in any one system;
when `ℝ ⊗_ℚ A` has no finite linear coordinate system it holds for every function. For the Harris
similitude group (`CentralSimpleUnitaryData`, finite-dimensional by `finite_rat`), the right
derivative `(R_X f)(g) = d/dt f(g exp(tX))|_{t = 0}` along `X ∈ 𝔤` is defined with the
exponential map `CentralSimpleUnitaryData.pointsExp`, and on smooth functions it is computed in
coordinates, preserves smoothness, is linear in `f` and in `X`, satisfies
`R_X R_Y - R_Y R_X = R_{[X, Y]}`, and is conjugated by right translation:
`R_k (R_X f) = R_{Ad(k) X} (R_k f)`. See `SimilitudeSmoothFunctions.md`.
-/

noncomputable section

open scoped TensorProduct ContDiff Topology
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Derivatives along linear vector fields -/

namespace SimilitudeCalculus

variable {Ed : Type*} [NormedAddCommGroup Ed] [NormedSpace ℝ Ed]

/-- The derivative of `F` along the linear vector field `T`: `y ↦ DF(y)(T y)`. -/
def fieldDerivative (F : Ed → ℂ) (T : Ed →L[ℝ] Ed) : Ed → ℂ :=
  fun y => fderiv ℝ F y (T y)

theorem contDiffOn_fieldDerivative {F : Ed → ℂ} {Ω : Set Ed} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (T : Ed →L[ℝ] Ed) :
    ContDiffOn ℝ ∞ (fieldDerivative F T) Ω :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hF).2.clm_apply T.contDiff.contDiffOn

/-- The derivative of `y ↦ DF(y)(T y)` along `S` at `y`. -/
theorem fieldDerivative_fieldDerivative {F : Ed → ℂ} {Ω : Set Ed} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (S T : Ed →L[ℝ] Ed) {y : Ed} (hy : y ∈ Ω) :
    fieldDerivative (fieldDerivative F T) S y =
      fderiv ℝ F y (T (S y)) + fderiv ℝ (fderiv ℝ F) y (S y) (T y) := by
  have hc : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
    (((hF.contDiffAt (hΩ.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h := hc.clm_apply T.hasFDerivAt
  change fderiv ℝ (fun z => fderiv ℝ F z (T z)) y (S y) = _
  rw [h.fderiv]
  simp

/-- The commutator of two derivatives along linear vector fields:
`S(T F) - T(S F) = DF(T S - S T)` at a point of an open set where `F` is `C^∞`. -/
theorem fieldDerivative_commutator {F : Ed → ℂ} {Ω : Set Ed} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (S T : Ed →L[ℝ] Ed) {y : Ed} (hy : y ∈ Ω) :
    fieldDerivative (fieldDerivative F T) S y - fieldDerivative (fieldDerivative F S) T y =
      fderiv ℝ F y (T (S y) - S (T y)) := by
  rw [fieldDerivative_fieldDerivative hΩ hF S T hy, fieldDerivative_fieldDerivative hΩ hF T S hy]
  have hsymm := (hF.contDiffAt (hΩ.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  rw [hsymm (S y) (T y), map_sub]
  ring

end SimilitudeCalculus

open SimilitudeCalculus

/-! ### Smooth functions on the real points -/

namespace AlgebraInvolution

section Coordinates

variable {A : Type w} [Ring A] [Algebra ℚ A]

/-- Right multiplication by `a` on `ℝ ⊗_ℚ A`, in the linear coordinates `c`:
`y ↦ c(c⁻¹(y) a)`. -/
def coordinateRightMul {d : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)) (a : ℝ ⊗[ℚ] A) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    (c.toLinearMap ∘ₗ LinearMap.mulRight ℝ a ∘ₗ c.symm.toLinearMap)

@[simp] theorem coordinateRightMul_apply {d : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ))
    (a x : ℝ ⊗[ℚ] A) : coordinateRightMul c a (c x) = c (x * a) := by
  simp [coordinateRightMul]

/-- The change of linear coordinates `c' ↦ c`. -/
def coordinateChange {d d' : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ))
    (c' : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d' → ℝ)) : (Fin d' → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (c'.symm.trans c).toLinearMap

@[simp] theorem coordinateChange_apply {d d' : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ))
    (c' : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d' → ℝ)) (x : ℝ ⊗[ℚ] A) :
    coordinateChange c c' (c' x) = c x := by
  simp [coordinateChange]

end Coordinates

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The algebra coordinate `x ∈ ℝ ⊗_ℚ A` of a real point `g = (x, c)`. -/
def Points.realElement {σ : AlgebraInvolution ℚ A} (g : σ.Points ℝ) : ℝ ⊗[ℚ] A :=
  ((g.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)

@[simp] theorem Points.realElement_mul {σ : AlgebraInvolution ℚ A} (g h : σ.Points ℝ) :
    (g * h).realElement = g.realElement * h.realElement :=
  rfl

/-- **Smoothness in the coordinates `c`**: near every point `g₀`, `f` agrees with a `C^∞` function
`F` on an open set `Ω` of the coordinate space, in the sense that `f g = F (c x)` for every point
`g = (x, c)` with `c x ∈ Ω`. -/
def IsSmoothIn {d : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)) (f : σ.Points ℝ → ℂ) : Prop :=
  ∀ g₀ : σ.Points ℝ, ∃ (Ω : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℂ),
    IsOpen Ω ∧ c g₀.realElement ∈ Ω ∧ ContDiffOn ℝ ∞ F Ω ∧
      ∀ g : σ.Points ℝ, c g.realElement ∈ Ω → f g = F (c g.realElement)

/-- **Smooth functions on `σ(ℝ)`**: `f` is smooth in every system of finite real linear
coordinates `c : ℝ ⊗_ℚ A ≃ₗ[ℝ] ℝ^d`. Given any one such system `c`, this is equivalent to
smoothness in `c` (`isSmoothReal_iff_isSmoothIn`); for finite-dimensional `A` a system exists
(`realLinearCoordinates`). If `ℝ ⊗_ℚ A` admits no finite linear coordinate system (for example
`A = ℚ[X]`), the condition is vacuous: every function satisfies it. -/
def IsSmoothReal (f : σ.Points ℝ → ℂ) : Prop :=
  ∀ (d : ℕ) (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)), σ.IsSmoothIn c f

variable {σ}

/-- Smoothness does not depend on the linear coordinates. -/
theorem IsSmoothIn.of_coordinates {d d' : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothIn c f) (c' : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d' → ℝ)) :
    σ.IsSmoothIn c' f := by
  intro g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf g₀
  refine ⟨coordinateChange c c' ⁻¹' Ω, F ∘ coordinateChange c c',
    hΩ.preimage (coordinateChange c c').continuous, ?_,
    hF.comp_continuousLinearMap (coordinateChange c c'), fun g hg => ?_⟩
  · rw [Set.mem_preimage, coordinateChange_apply]
    exact hg₀
  · rw [Set.mem_preimage, coordinateChange_apply] at hg
    rw [Function.comp_apply, coordinateChange_apply, hfF g hg]

theorem isSmoothReal_of_isSmoothIn {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothIn c f) : σ.IsSmoothReal f :=
  fun _ c' => hf.of_coordinates c'

/-- For a supplied system of finite real linear coordinates `c`, smoothness is smoothness
in `c`. -/
theorem isSmoothReal_iff_isSmoothIn {d : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ))
    (f : σ.Points ℝ → ℂ) : σ.IsSmoothReal f ↔ σ.IsSmoothIn c f :=
  ⟨fun hf => hf d c, isSmoothReal_of_isSmoothIn⟩

variable (A) in
/-- Linear coordinates of `ℝ ⊗_ℚ A` from a chosen basis, when `A` is finite-dimensional. -/
def realLinearCoordinates [Module.Finite ℚ A] :
    (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) :=
  (Module.finBasis ℝ (ℝ ⊗[ℚ] A)).equivFun

theorem IsSmoothReal.isSmoothIn [Module.Finite ℚ A] {f : σ.Points ℝ → ℂ}
    (hf : σ.IsSmoothReal f) : σ.IsSmoothIn (realLinearCoordinates A) f :=
  hf _ _

section Operations

variable {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}

theorem isSmoothIn_const (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)) (a : ℂ) :
    σ.IsSmoothIn c fun _ => a :=
  fun _ => ⟨Set.univ, fun _ => a, isOpen_univ, Set.mem_univ _, contDiffOn_const,
    fun _ _ => rfl⟩

theorem IsSmoothIn.add {f₁ f₂ : σ.Points ℝ → ℂ} (h₁ : σ.IsSmoothIn c f₁)
    (h₂ : σ.IsSmoothIn c f₂) : σ.IsSmoothIn c (f₁ + f₂) := by
  intro g₀
  obtain ⟨Ω₁, F₁, hΩ₁, hg₁, hF₁, hf₁⟩ := h₁ g₀
  obtain ⟨Ω₂, F₂, hΩ₂, hg₂, hF₂, hf₂⟩ := h₂ g₀
  exact ⟨Ω₁ ∩ Ω₂, F₁ + F₂, hΩ₁.inter hΩ₂, ⟨hg₁, hg₂⟩,
    (hF₁.mono Set.inter_subset_left).add (hF₂.mono Set.inter_subset_right),
    fun g hg => by rw [Pi.add_apply, Pi.add_apply, hf₁ g hg.1, hf₂ g hg.2]⟩

theorem IsSmoothIn.const_smul {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothIn c f) (a : ℂ) :
    σ.IsSmoothIn c (a • f) := by
  intro g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf g₀
  exact ⟨Ω, fun y => a * F y, hΩ, hg₀, contDiffOn_const.mul hF,
    fun g hg => by rw [Pi.smul_apply, smul_eq_mul, hfF g hg]⟩

/-- A local model of `f` at `g k` gives a local model of `g ↦ f(g k)` at `g`. -/
theorem localModel_mul_right {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    {f : σ.Points ℝ → ℂ}
    (hfF : ∀ g : σ.Points ℝ, c g.realElement ∈ Ω → f g = F (c g.realElement))
    (k : σ.Points ℝ) (g : σ.Points ℝ)
    (hg : c g.realElement ∈ coordinateRightMul c k.realElement ⁻¹' Ω) :
    f (g * k) = (F ∘ coordinateRightMul c k.realElement) (c g.realElement) := by
  rw [Set.mem_preimage, coordinateRightMul_apply, ← Points.realElement_mul] at hg
  rw [Function.comp_apply, coordinateRightMul_apply, ← Points.realElement_mul, hfF _ hg]

/-- Right translation preserves smoothness. -/
theorem IsSmoothIn.comp_mul_right {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothIn c f)
    (k : σ.Points ℝ) : σ.IsSmoothIn c fun g => f (g * k) := by
  intro g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf (g₀ * k)
  refine ⟨coordinateRightMul c k.realElement ⁻¹' Ω, F ∘ coordinateRightMul c k.realElement,
    hΩ.preimage (coordinateRightMul c k.realElement).continuous, ?_,
    hF.comp_continuousLinearMap _, localModel_mul_right hfF k⟩
  rw [Set.mem_preimage, coordinateRightMul_apply, ← Points.realElement_mul]
  exact hg₀

theorem isSmoothReal_const (a : ℂ) : σ.IsSmoothReal fun _ => a :=
  fun _ c => isSmoothIn_const c a

theorem IsSmoothReal.add {f₁ f₂ : σ.Points ℝ → ℂ} (h₁ : σ.IsSmoothReal f₁)
    (h₂ : σ.IsSmoothReal f₂) : σ.IsSmoothReal (f₁ + f₂) :=
  fun d c => (h₁ d c).add (h₂ d c)

theorem IsSmoothReal.const_smul {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f) (a : ℂ) :
    σ.IsSmoothReal (a • f) :=
  fun d c => (hf d c).const_smul a

theorem IsSmoothReal.comp_mul_right {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f)
    (k : σ.Points ℝ) : σ.IsSmoothReal fun g => f (g * k) :=
  fun d c => (hf d c).comp_mul_right k

end Operations

end AlgebraInvolution

/-! ### The right derivative on the Harris similitude group -/

namespace CentralSimpleUnitaryData

open AlgebraInvolution

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **The right derivative** along `X ∈ 𝔤`: `(R_X f)(g) = d/dt f(g exp(tX))|_{t = 0}`. -/
def rightDerivative (X : D.realLieAlgebra) (f : D.rationalInvolution.Points ℝ → ℂ) :
    D.rationalInvolution.Points ℝ → ℂ :=
  fun g => deriv (fun t : ℝ => f (g * D.pointsExp C (t • X))) 0

theorem realElement_mul_pointsExp (g : D.rationalInvolution.Points ℝ) (t : ℝ)
    (X : D.realLieAlgebra) :
    (g * D.pointsExp C (t • X)).realElement =
      g.realElement * D.realExp C (t • (X : ℝ ⊗[ℚ] A)) :=
  rfl

/-- In linear coordinates, `t ↦ c(a exp(tX))` has derivative `c(a X)` at `0`. -/
theorem hasDerivAt_coordinates_mul_realExp {d : ℕ} (c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ))
    (a X : ℝ ⊗[ℚ] A) :
    HasDerivAt (fun t : ℝ => c (a * D.realExp C (t • X))) (c (a * X)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have h := D.hasDerivAt_realExp_smul C X
    ((LinearMap.proj i ∘ₗ c.toLinearMap) ∘ₗ LinearMap.mulLeft ℝ a)
  simpa using h

variable {D C}

/-- **The right derivative in coordinates**: if `f g = F (c x)` near `g = (x, c)` with `F` of
class `C^∞` on an open set `Ω`, then `t ↦ f(g exp(tX))` has derivative `DF(c x)(c(x X))` at `0`. -/
theorem hasDerivAt_of_localModel {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hfF : ∀ g : D.rationalInvolution.Points ℝ, c g.realElement ∈ Ω → f g = F (c g.realElement))
    (X : D.realLieAlgebra) {g : D.rationalInvolution.Points ℝ} (hg : c g.realElement ∈ Ω) :
    HasDerivAt (fun t : ℝ => f (g * D.pointsExp C (t • X)))
      (fderiv ℝ F (c g.realElement) (c (g.realElement * X))) 0 := by
  have hγ := D.hasDerivAt_coordinates_mul_realExp C c g.realElement (X : ℝ ⊗[ℚ] A)
  have hγ0 : c g.realElement =
      c (g.realElement * D.realExp C ((0 : ℝ) • (X : ℝ ⊗[ℚ] A))) := by
    rw [zero_smul, realExp_zero, mul_one]
  have hFd : HasFDerivAt F (fderiv ℝ F (c g.realElement)) (c g.realElement) :=
    ((hF.contDiffAt (hΩ.mem_nhds hg)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hFd hγ hγ0
  apply hcomp.congr_of_eventuallyEq
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      c (g.realElement * D.realExp C (t • (X : ℝ ⊗[ℚ] A))) ∈ Ω :=
    hγ.continuousAt.preimage_mem_nhds (by rw [← hγ0]; exact hΩ.mem_nhds hg)
  filter_upwards [hev] with t ht
  rw [← realElement_mul_pointsExp] at ht
  rw [hfF _ ht, realElement_mul_pointsExp, Function.comp_apply]

theorem rightDerivative_eq_of_localModel {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hfF : ∀ g : D.rationalInvolution.Points ℝ, c g.realElement ∈ Ω → f g = F (c g.realElement))
    (X : D.realLieAlgebra) {g : D.rationalInvolution.Points ℝ} (hg : c g.realElement ∈ Ω) :
    D.rightDerivative C X f g = fderiv ℝ F (c g.realElement) (c (g.realElement * X)) :=
  (hasDerivAt_of_localModel hΩ hF hfF X hg).deriv

/-- The right derivative in coordinates, as the derivative of `F` along the linear vector field
`y ↦ c(c⁻¹(y) X)`. -/
theorem rightDerivative_eq_fieldDerivative {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hfF : ∀ g : D.rationalInvolution.Points ℝ, c g.realElement ∈ Ω → f g = F (c g.realElement))
    (X : D.realLieAlgebra) (g : D.rationalInvolution.Points ℝ) (hg : c g.realElement ∈ Ω) :
    D.rightDerivative C X f g =
      fieldDerivative F (coordinateRightMul c (X : ℝ ⊗[ℚ] A)) (c g.realElement) := by
  rw [rightDerivative_eq_of_localModel hΩ hF hfF X hg, fieldDerivative, coordinateRightMul_apply]

/-- The right derivative of a smooth function is smooth. -/
theorem isSmoothIn_rightDerivative {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (X : D.realLieAlgebra) : D.rationalInvolution.IsSmoothIn c (D.rightDerivative C X f) := by
  intro g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf g₀
  exact ⟨Ω, fieldDerivative F (coordinateRightMul c (X : ℝ ⊗[ℚ] A)), hΩ, hg₀,
    contDiffOn_fieldDerivative hΩ hF _, rightDerivative_eq_fieldDerivative hΩ hF hfF X⟩

theorem isSmoothReal_rightDerivative {f : D.rationalInvolution.Points ℝ → ℂ}
    (hf : D.rationalInvolution.IsSmoothReal f) (X : D.realLieAlgebra) :
    D.rationalInvolution.IsSmoothReal (D.rightDerivative C X f) :=
  fun d c => isSmoothIn_rightDerivative (hf d c) X

/-- `R_X (f₁ + f₂) = R_X f₁ + R_X f₂` for smooth `f₁, f₂`. -/
theorem rightDerivative_add {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f₁ f₂ : D.rationalInvolution.Points ℝ → ℂ} (h₁ : D.rationalInvolution.IsSmoothIn c f₁)
    (h₂ : D.rationalInvolution.IsSmoothIn c f₂) (X : D.realLieAlgebra) :
    D.rightDerivative C X (f₁ + f₂) = D.rightDerivative C X f₁ + D.rightDerivative C X f₂ := by
  funext g
  obtain ⟨Ω₁, F₁, hΩ₁, hg₁, hF₁, hf₁⟩ := h₁ g
  obtain ⟨Ω₂, F₂, hΩ₂, hg₂, hF₂, hf₂⟩ := h₂ g
  have h1 := hasDerivAt_of_localModel (C := C) hΩ₁ hF₁ hf₁ X hg₁
  have h2 := hasDerivAt_of_localModel (C := C) hΩ₂ hF₂ hf₂ X hg₂
  rw [Pi.add_apply, rightDerivative, rightDerivative, rightDerivative, h1.deriv, h2.deriv]
  exact (h1.add h2).deriv

/-- `R_X (a f) = a R_X f` for smooth `f`. -/
theorem rightDerivative_smul {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (a : ℂ) (X : D.realLieAlgebra) :
    D.rightDerivative C X (a • f) = a • D.rightDerivative C X f := by
  funext g
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf g
  have h := hasDerivAt_of_localModel (C := C) hΩ hF hfF X hg
  rw [Pi.smul_apply, smul_eq_mul, rightDerivative, rightDerivative, h.deriv]
  exact (h.const_mul a).deriv

/-- `R_{X + Y} f = R_X f + R_Y f` for smooth `f`. -/
theorem rightDerivative_add_left {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (X Y : D.realLieAlgebra) :
    D.rightDerivative C (X + Y) f = D.rightDerivative C X f + D.rightDerivative C Y f := by
  funext g
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf g
  rw [Pi.add_apply, rightDerivative_eq_of_localModel hΩ hF hfF _ hg,
    rightDerivative_eq_of_localModel hΩ hF hfF _ hg,
    rightDerivative_eq_of_localModel hΩ hF hfF _ hg,
    show ((X + Y : D.realLieAlgebra) : ℝ ⊗[ℚ] A) = X + Y from rfl, mul_add, map_add, map_add]

/-- `R_{r X} f = r R_X f` for smooth `f` and real `r`. -/
theorem rightDerivative_smul_left {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (r : ℝ) (X : D.realLieAlgebra) :
    D.rightDerivative C (r • X) f = r • D.rightDerivative C X f := by
  funext g
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf g
  rw [Pi.smul_apply, rightDerivative_eq_of_localModel hΩ hF hfF _ hg,
    rightDerivative_eq_of_localModel hΩ hF hfF _ hg,
    show ((r • X : D.realLieAlgebra) : ℝ ⊗[ℚ] A) = r • (X : ℝ ⊗[ℚ] A) from rfl, mul_smul_comm,
    map_smul, map_smul]

/-- **`R_X R_Y - R_Y R_X = R_{[X, Y]}`** on smooth functions. -/
theorem rightDerivative_commutator {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (X Y : D.realLieAlgebra) :
    D.rightDerivative C X (D.rightDerivative C Y f) -
        D.rightDerivative C Y (D.rightDerivative C X f) =
      D.rightDerivative C ⁅X, Y⁆ f := by
  funext g
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf g
  have hY := rightDerivative_eq_fieldDerivative (C := C) hΩ hF hfF Y
  have hX := rightDerivative_eq_fieldDerivative (C := C) hΩ hF hfF X
  rw [Pi.sub_apply,
    rightDerivative_eq_fieldDerivative hΩ (contDiffOn_fieldDerivative hΩ hF _) hY X g hg,
    rightDerivative_eq_fieldDerivative hΩ (contDiffOn_fieldDerivative hΩ hF _) hX Y g hg,
    fieldDerivative_commutator hΩ hF _ _ hg, rightDerivative_eq_of_localModel hΩ hF hfF _ hg]
  congr 1
  simp only [coordinateRightMul_apply, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, mul_sub, ← mul_assoc, map_sub]

/-- **Right translation conjugates the right derivative**:
`R_X f (g k) = R_{Ad(k) X} (f(· k)) (g)`, i.e. `R_k (R_X f) = R_{Ad(k) X} (R_k f)`. -/
theorem rightDerivative_comp_mul_right {d : ℕ} {c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin d → ℝ)}
    {f : D.rationalInvolution.Points ℝ → ℂ} (hf : D.rationalInvolution.IsSmoothIn c f)
    (X : D.realLieAlgebra) (k : D.rationalInvolution.Points ℝ) :
    (fun g => D.rightDerivative C X f (g * k)) =
      D.rightDerivative C (D.realAdjoint k X) (fun g => f (g * k)) := by
  funext g
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf (g * k)
  set M := coordinateRightMul c k.realElement with hM
  have hg' : c g.realElement ∈ M ⁻¹' Ω := by
    rw [Set.mem_preimage, hM, coordinateRightMul_apply, ← Points.realElement_mul]
    exact hg
  have hMd : HasFDerivAt (F ∘ M) ((fderiv ℝ F (M (c g.realElement))).comp M)
      (c g.realElement) := by
    have hy : M (c g.realElement) ∈ Ω := hg'
    exact (((hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).comp _
      M.hasFDerivAt
  rw [rightDerivative_eq_of_localModel hΩ hF hfF X hg,
    rightDerivative_eq_of_localModel (hΩ.preimage M.continuous)
      (hF.comp_continuousLinearMap M) (localModel_mul_right hfF k) _ hg', hMd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hM, coordinateRightMul_apply,
    Points.realElement_mul]
  congr 2
  symm
  change g.realElement * (k.realElement * X * ((k.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)) *
    k.realElement = _
  have hk : ((k.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * k.realElement = 1 := Units.inv_mul _
  simp only [mul_assoc, hk, mul_one]

end CentralSimpleUnitaryData

end Langlands.Shimura
