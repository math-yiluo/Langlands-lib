import Langlands.Representation.NormalizedIntertwining.Archimedean.FlagMultipliers
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonSphericalIntegral
import Langlands.Global.ArchimedeanCompact

/-!
# Nonvanishing of convergent intertwining integrals

Let `B` be a block shape of `N`, `π` a family of blocks on `B`, `σ` a permutation of the blocks
and `A : I(π, s) → I(σπ, σs)` a linear map given on the `K`-finite vectors by the convergent
intertwining integral `(A f)(g) = ∫ f(w_σ⁻¹ n(x) g) dx`. If `A = 0`, then the `K`-finite part of
`I(π, s)` is zero; so `A ≠ 0` as soon as `I(π, s)` has a nonzero `K`-finite vector. The proof
tests `A` against the products of `f` with polynomials in the flag Gram coordinates of a smooth
compact Iwasawa factor. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

namespace LeviTensor.CompactFactor

variable (κ : CompactFactor F N)

/-- Along a continuous map into `GL_N(F)`, the compact factor `κ` is continuous. -/
theorem continuous_comp {X : Type*} [TopologicalSpace X] {φ : X → Langlands.GeneralLinear N F}
    (hφ : Continuous φ) :
    Continuous fun x => κ.toFun (φ x : Matrix (Fin N) (Fin N) F) :=
  continuous_pi fun i => continuous_pi fun j =>
    (κ.contDiffOn i j).continuousOn.comp_continuous (Units.continuous_val.comp hφ)
      fun x => (φ x).isUnit

end LeviTensor.CompactFactor

variable (F) in
/-- The range of the flag coordinates on the unitary group, a subset of `ℝ^{FlagIndex B}`. -/
def flagRange (B : BlockShape N) : Set (FlagIndex B → ℝ) :=
  Set.range fun X : Matrix.unitaryGroup (Fin N) F =>
    fun α => flagCoordinate B α (X : Matrix (Fin N) (Fin N) F)

theorem isCompact_flagRange (B : BlockShape N) : IsCompact (flagRange F B) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin N) F) :=
    isCompact_iff_compactSpace.mp (Langlands.Global.isCompact_unitaryMatrix F N)
  exact isCompact_range (continuous_pi fun α =>
    (continuous_flagCoordinate B α).comp continuous_subtype_val)

variable {B : BlockShape N}

/-- **Nonvanishing of convergent intertwining integrals.** If a linear map `A` is given on the
`K`-finite vectors of `I(π, s)` by the convergent intertwining integral and `A = 0`, then every
`K`-finite vector of `I(π, s)` is zero. Here `F` carries a smooth compact Iwasawa factor `κ`. -/
theorem eq_zero_of_isIntertwiningIntegral_of_eq_zero (κ : LeviTensor.CompactFactor F N)
    [MeasurableSpace F] [BorelSpace F] {μ : AdditiveHaarMeasure F}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (h0 : A = 0) (f : inducedKFinite π s) : f = 0 := by
  classical
  -- The compact range of the flag coordinates on the unitary group.
  set K : Set (FlagIndex B → ℝ) := flagRange F B with hKdef
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_flagRange B)
  let c : FlagIndex B → C(K, ℝ) := fun α =>
    ⟨fun y => (y : FlagIndex B → ℝ) α, (continuous_apply α).comp continuous_subtype_val⟩
  have hc : ∀ y y' : K, (∀ α, c α y = c α y') → y = y' :=
    fun y y' h => Subtype.ext (funext h)
  let ν : Measure (InversionCoordinates B σ → F) := Measure.pi fun _ => μ.measure
  refine Subtype.ext (funext fun h => ?_)
  show (f : Langlands.GeneralLinear N F → ℂ) h = 0
  set g : Langlands.GeneralLinear N F :=
    ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ 0)⁻¹ * h with hg
  let G : (InversionCoordinates B σ → F) → Langlands.GeneralLinear N F :=
    fun x => (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g
  have hG : Continuous G := continuous_inversionIntegralArgument σ g
  let H : (InversionCoordinates B σ → F) → ℂ := fun x => (f : Langlands.GeneralLinear N F → ℂ) (G x)
  have hHc : Continuous H := f.2.1.1.continuous.comp hG
  have hHint : Integrable H ν := (hA f g).1
  let Ψ : (InversionCoordinates B σ → F) → K := fun x =>
    ⟨fun α => flagCoordinate B α (κ.toFun (G x)), ⟨⟨κ.toFun (G x), κ.mem (G x)⟩, rfl⟩⟩
  have hΨ : Continuous Ψ :=
    (continuous_pi fun α => (continuous_flagCoordinate B α).comp (κ.continuous_comp hG)).subtype_mk _
  have hΨinj : Function.Injective Ψ := by
    intro x x' hxx'
    have hcoord : ∀ α, flagCoordinate B α (κ.toFun (G x)) = flagCoordinate B α (κ.toFun (G x')) :=
      fun α => congrFun (congrArg Subtype.val hxx') α
    have hpar := κ.mul_inv_mem_parabolic_of_flagGram_eq B
      (fun i => flagGram_eq_of_flagCoordinate_eq B hcoord i)
    have hsplit : G x' * (G x)⁻¹ = ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x') *
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x)⁻¹ := by
      simp only [G]
      group
    rw [hsplit] at hpar
    exact (eq_of_mem_parabolic_weyl_inversionRadical B σ hpar).symm
  have hmom : ∀ P : MvPolynomial (FlagIndex B) ℂ,
      ∫ x, H x * MvPolynomial.eval (fun α => (c α (Ψ x) : ℂ)) P ∂ν = 0 := by
    intro P
    have hP := (hA ⟨_, κ.flagPolynomial_mul_mem_inducedKFinite B P f.2⟩ g).2
    rw [h0] at hP
    have hP' : ∫ x, κ.flagPolynomial B P (G x) * (f : Langlands.GeneralLinear N F → ℂ) (G x) ∂ν
        = 0 := by
      simpa using hP
    rw [← hP']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (f : Langlands.GeneralLinear N F → ℂ) (G x) * κ.flagPolynomial B P (G x) =
      κ.flagPolynomial B P (G x) * (f : Langlands.GeneralLinear N F → ℂ) (G x)
    exact mul_comm _ _
  have hae : H =ᵐ[ν] 0 :=
    ae_eq_zero_of_integral_mul_polynomial_eq_zero hHint hΨ hΨinj c hc hmom
  have hH0 : H = 0 := (Continuous.ae_eq_iff_eq ν hHc continuous_const).mp hae
  have h1 := congrFun hH0 0
  have hG0 : G 0 = h := by
    simp only [G, hg]
    exact mul_inv_cancel_left _ _
  simpa only [H, hG0, Pi.zero_apply] using h1

/-- An intertwining map given by the convergent intertwining integral is nonzero as soon as
`I(π, s)` has a nonzero `K`-finite vector. -/
theorem isIntertwiningIntegral_ne_zero (κ : LeviTensor.CompactFactor F N)
    [MeasurableSpace F] [BorelSpace F] {μ : AdditiveHaarMeasure F}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) {f : inducedKFinite π s} (hf : f ≠ 0) : A ≠ 0 :=
  fun h0 => hf (eq_zero_of_isIntertwiningIntegral_of_eq_zero κ hA h0 f)

/-- Over `ℝ`, an intertwining map given by the convergent intertwining integral is nonzero as
soon as `I(π, s)` has a nonzero `K`-finite vector. -/
theorem real_isIntertwiningIntegral_ne_zero {B : BlockShape N} {μ : AdditiveHaarMeasure ℝ}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks ℝ B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) {f : inducedKFinite π s} (hf : f ≠ 0) : A ≠ 0 :=
  isIntertwiningIntegral_ne_zero (LeviTensor.realCompactFactor N) hA hf

/-- Over `ℂ`, an intertwining map given by the convergent intertwining integral is nonzero as
soon as `I(π, s)` has a nonzero `K`-finite vector. -/
theorem complex_isIntertwiningIntegral_ne_zero {B : BlockShape N} {μ : AdditiveHaarMeasure ℂ}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks ℂ B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) {f : inducedKFinite π s} (hf : f ≠ 0) : A ≠ 0 :=
  isIntertwiningIntegral_ne_zero (LeviTensor.complexCompactFactor N) hA hf

end Langlands.NormalizedIntertwining.Archimedean
