import Langlands.Global.ArchimedeanCharacterMultiplier
import Langlands.Representation.Archimedean.EnvelopingInduction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Holomorphic exponential families of smooth archimedean functions

Fix finitely many smooth functions `Λ₁, …, Λᵣ` on the archimedean group `GL_n(F ⊗ ℝ)`. For a
parameter `ν ∈ ℂʳ` and a smooth function `φ`, the product `exp(∑ⱼ νⱼ Λⱼ) φ` is smooth. This
module shows that the value at any point of any element of the universal enveloping algebra
applied to it depends holomorphically on `ν`.

The proof uses the class of families `ν ↦ exp(∑ⱼ νⱼ Λⱼ) ∑ᵢ qᵢ(ν) φᵢ` with finitely many entire
coefficients `qᵢ` and fixed smooth functions `φᵢ` (`IsEntireExpFamily`). By the Leibniz and
chain rules, a directional derivative `X` sends such a family to
`exp(∑ⱼ νⱼ Λⱼ) (∑ᵢ qᵢ(ν) X φᵢ + ∑ᵢ ∑ⱼ νⱼ qᵢ(ν) (X Λⱼ) φᵢ)`, again in the class; induction on the
enveloping algebra gives the same for all of its elements.
-/

noncomputable section

universe u

open scoped Classical Manifold ContDiff Matrix.Norms.Operator TensorProduct
open Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArchimedeanGL

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exponential of a smooth function is smooth. -/
def expSmooth (f : SmoothFunctions F n) : SmoothFunctions F n :=
  ⟨fun g => Complex.exp (f.val g), by
    change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ℂ) ∞
      (fun x : ArchimedeanGL F n => Complex.exp (f.val ((archimedeanGLCoordinates F n).symm x)))
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp_contMDiff f.property⟩

@[simp]
theorem expSmooth_apply (f : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    (expSmooth f).val g = Complex.exp (f.val g) := rfl

/-- The product of two smooth functions, as a smooth function. -/
def smoothMul (f h : SmoothFunctions F n) : SmoothFunctions F n :=
  ⟨fun g => f.val g * h.val g, mul_mem_smoothFunctions f h⟩

@[simp]
theorem smoothMul_apply (f h : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    (smoothMul f h).val g = f.val g * h.val g := rfl

/-- The Leibniz rule for the directional differential. -/
theorem smoothDifferential_smoothMul_apply (X : RealLieAlgebra F n)
    (f h : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    (smoothDifferential F n X (smoothMul f h)).val g =
      f.val g * (smoothDifferential F n X h).val g +
        (smoothDifferential F n X f).val g * h.val g := by
  have hfd := (coordinateExtension_contDiffAt F n f
    (archimedeanGLCoordinates F n g)).differentiableAt (by simp)
  have hhd := (coordinateExtension_contDiffAt F n h
    (archimedeanGLCoordinates F n g)).differentiableAt (by simp)
  have he : coordinateExtension F n (smoothMul f h) =
      fun a => coordinateExtension F n f a * coordinateExtension F n h a := rfl
  rw [smoothDifferential_apply, smoothDifferential_apply, smoothDifferential_apply, he,
    fderiv_fun_mul hfd hhd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    coordinateExtension_apply, ContinuousMulEquiv.symm_apply_apply]
  ring

/-- The chain rule for the exponential of a smooth function. -/
theorem smoothDifferential_expSmooth_apply (X : RealLieAlgebra F n)
    (f : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    (smoothDifferential F n X (expSmooth f)).val g =
      Complex.exp (f.val g) * (smoothDifferential F n X f).val g := by
  have hfd := (coordinateExtension_contDiffAt F n f
    (archimedeanGLCoordinates F n g)).differentiableAt (by simp)
  have he : coordinateExtension F n (expSmooth f) =
      fun a => Complex.exp (coordinateExtension F n f a) := rfl
  rw [smoothDifferential_apply, smoothDifferential_apply, he, hfd.hasFDerivAt.cexp.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, coordinateExtension_apply,
    ContinuousMulEquiv.symm_apply_apply]

section Family

variable {r : ℕ} (Λ : Fin r → SmoothFunctions F n)

/-- The smooth function `exp(∑ⱼ νⱼ Λⱼ) φ`. -/
def expMul (ν : Fin r → ℂ) (φ : SmoothFunctions F n) : SmoothFunctions F n :=
  smoothMul (expSmooth (∑ j, ν j • Λ j)) φ

theorem expMul_apply (ν : Fin r → ℂ) (φ : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    (expMul Λ ν φ).val g = Complex.exp (∑ j, ν j * (Λ j).val g) * φ.val g := by
  simp [expMul, Finset.sum_apply, smul_eq_mul]

/-- Families `ν ↦ exp(∑ⱼ νⱼ Λⱼ) ∑ᵢ qᵢ(ν) φᵢ` with finitely many entire coefficients `qᵢ` and
fixed smooth functions `φᵢ`. -/
def IsEntireExpFamily (G : (Fin r → ℂ) → SmoothFunctions F n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (q : ι → (Fin r → ℂ) → ℂ) (φ : ι → SmoothFunctions F n),
    (∀ i, Differentiable ℂ (q i)) ∧ ∀ ν, G ν = expMul Λ ν (∑ i, q i ν • φ i)

variable {Λ}

theorem isEntireExpFamily_expMul (φ : SmoothFunctions F n) :
    IsEntireExpFamily Λ (fun ν => expMul Λ ν φ) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ => φ, fun _ => differentiable_const _,
    fun ν => by simp⟩

theorem IsEntireExpFamily.add {G H : (Fin r → ℂ) → SmoothFunctions F n}
    (hG : IsEntireExpFamily Λ G) (hH : IsEntireExpFamily Λ H) :
    IsEntireExpFamily Λ (fun ν => G ν + H ν) := by
  obtain ⟨ι, _, q, φ, hq, hG⟩ := hG
  obtain ⟨κ, _, q', φ', hq', hH⟩ := hH
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim q q', Sum.elim φ φ', ?_, fun ν => ?_⟩
  · rintro (i | k)
    · exact hq i
    · exact hq' k
  · change G ν + H ν = _
    rw [hG, hH]
    apply Subtype.ext
    funext g
    simp only [Submodule.coe_add, Pi.add_apply, expMul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem IsEntireExpFamily.smul (a : ℂ) {G : (Fin r → ℂ) → SmoothFunctions F n}
    (hG : IsEntireExpFamily Λ G) : IsEntireExpFamily Λ (fun ν => a • G ν) := by
  obtain ⟨ι, _, q, φ, hq, hG⟩ := hG
  refine ⟨ι, inferInstance, fun i ν => a * q i ν, φ, fun i => (hq i).const_mul a,
    fun ν => ?_⟩
  change a • G ν = _
  rw [hG]
  apply Subtype.ext
  funext g
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, expMul_apply,
    Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A directional derivative preserves the class of entire exponential families. -/
theorem IsEntireExpFamily.map_smoothDifferential (X : RealLieAlgebra F n)
    {G : (Fin r → ℂ) → SmoothFunctions F n} (hG : IsEntireExpFamily Λ G) :
    IsEntireExpFamily Λ (fun ν => smoothDifferential F n X (G ν)) := by
  obtain ⟨ι, _, q, φ, hq, hG⟩ := hG
  refine ⟨ι ⊕ (ι × Fin r), inferInstance,
    Sum.elim q (fun ij ν => ν ij.2 * q ij.1 ν),
    Sum.elim (fun i => smoothDifferential F n X (φ i))
      (fun ij => smoothMul (smoothDifferential F n X (Λ ij.2)) (φ ij.1)), ?_, fun ν => ?_⟩
  · rintro (i | ⟨i, j⟩)
    · exact hq i
    · exact (differentiable_apply j).mul (hq i)
  · change smoothDifferential F n X (G ν) = _
    rw [hG]
    apply Subtype.ext
    funext g
    change (smoothDifferential F n X
      (smoothMul (expSmooth (∑ j, ν j • Λ j)) (∑ i, q i ν • φ i))).val g = _
    rw [smoothDifferential_smoothMul_apply, smoothDifferential_expSmooth_apply, expMul_apply]
    have hS : (∑ j, ν j • Λ j : SmoothFunctions F n).val g = ∑ j, ν j * (Λ j).val g := by
      simp [Finset.sum_apply]
    have hXS : (smoothDifferential F n X (∑ j, ν j • Λ j)).val g =
        ∑ j, ν j * (smoothDifferential F n X (Λ j)).val g := by
      simp [Finset.sum_apply]
    have hψ : (∑ i, q i ν • φ i : SmoothFunctions F n).val g = ∑ i, q i ν * (φ i).val g := by
      simp [Finset.sum_apply]
    have hXψ : (smoothDifferential F n X (∑ i, q i ν • φ i)).val g =
        ∑ i, q i ν * (smoothDifferential F n X (φ i)).val g := by
      simp [Finset.sum_apply]
    have hR : (∑ i : ι ⊕ (ι × Fin r), Sum.elim q (fun ij ν => ν ij.2 * q ij.1 ν) i ν •
        Sum.elim (fun i => smoothDifferential F n X (φ i))
          (fun ij => smoothMul (smoothDifferential F n X (Λ ij.2)) (φ ij.1)) i :
          SmoothFunctions F n).val g =
        ∑ i, q i ν * (smoothDifferential F n X (φ i)).val g +
          ∑ i, ∑ j, ν j * q i ν * ((smoothDifferential F n X (Λ j)).val g * (φ i).val g) := by
      simp [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have key : (Complex.exp (∑ j, ν j * (Λ j).val g) *
          ∑ j, ν j * (smoothDifferential F n X (Λ j)).val g) * ∑ i, q i ν * (φ i).val g =
        Complex.exp (∑ j, ν j * (Λ j).val g) *
          ∑ i, ∑ j, ν j * q i ν * ((smoothDifferential F n X (Λ j)).val g * (φ i).val g) := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [expSmooth_apply, hS, hXS, hψ, hXψ, hR, key, mul_add]

/-- Every element of the universal enveloping algebra preserves the class of entire
exponential families. -/
theorem IsEntireExpFamily.map_envelopingAction (u : EnvelopingAlgebra F n) :
    ∀ G : (Fin r → ℂ) → SmoothFunctions F n, IsEntireExpFamily Λ G →
      IsEntireExpFamily Λ (fun ν => envelopingAction F n u (G ν)) := by
  induction u using Langlands.Archimedean.InfinitesimalCharacter.envInduction with
  | algebraMap a =>
    intro G hG
    simpa [Algebra.algebraMap_eq_smul_one] using hG.smul a
  | ι x =>
    intro G hG
    change IsEntireExpFamily Λ (fun ν => envelopingAction F n (envelopingGenerator F n x) (G ν))
    simp only [envelopingAction_generator]
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      simp only [complexSmoothLieAction_tmul, LinearMap.smul_apply]
      exact (hG.map_smoothDifferential X).smul z
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      exact hx.add hy
  | mul a b ha hb =>
    intro G hG
    simpa only [map_mul, Module.End.mul_apply] using ha _ (hb G hG)
  | add a b ha hb =>
    intro G hG
    simpa only [map_add, LinearMap.add_apply] using (ha G hG).add (hb G hG)

/-- The values of an entire exponential family are entire in the parameter. -/
theorem IsEntireExpFamily.differentiable_eval {G : (Fin r → ℂ) → SmoothFunctions F n}
    (hG : IsEntireExpFamily Λ G)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    Differentiable ℂ (fun ν => (G ν).val g) := by
  obtain ⟨ι, _, q, φ, hq, hG⟩ := hG
  simp only [hG, expMul_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine (Complex.differentiable_exp.comp
    (Differentiable.fun_sum fun j _ => (differentiable_apply j).mul_const _)).mul
    (Differentiable.fun_sum fun i _ => (hq i).mul_const _)

variable (Λ) in
/-- **Holomorphy in the exponent.** For every element `u` of the enveloping algebra, every
smooth `φ` and every point `g`, the value `(u · exp(∑ⱼ νⱼ Λⱼ) φ)(g)` is entire in `ν`. -/
theorem differentiable_envelopingAction_expMul (u : EnvelopingAlgebra F n)
    (φ : SmoothFunctions F n)
    (g : Matrix.GeneralLinearGroup (Fin n) (NumberField.InfiniteAdeleRing F)) :
    Differentiable ℂ (fun ν => (envelopingAction F n u (expMul Λ ν φ)).val g) :=
  (IsEntireExpFamily.map_envelopingAction u _ (isEntireExpFamily_expMul φ)).differentiable_eval g

end Family

end Langlands.Global.ArchimedeanGL
