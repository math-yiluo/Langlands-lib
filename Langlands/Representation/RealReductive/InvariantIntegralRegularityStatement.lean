import Langlands.Representation.RealReductive.InvariantIntegral
import Langlands.Representation.RealReductive.Schwartz

/-!
# Regularity of Harish-Chandra's invariant integral

The statement S14.3 of the design note `notes/representation/real-reductive-groups-design.md`
(work package WP14): absolute convergence, smoothness and Schwartz bounds of the invariant
integral `F_f^H` of D14.2 off the walls of the imaginary roots, compact support for compactly
supported `f`, smoothness across the walls of the compact imaginary roots, and the behaviour
under the normalizer of `H`.

The module first sets up calculus on the ρ-cover `H̃`: derivatives along the lifts
`t ↦ (h exp(tY), z e^{t ρ(Y)})` of the one-parameter subgroups of `H`, for `Y` in
`𝔥 ∩ ⁰𝔤` (the Lie algebra of `H` when `𝔥` is a Cartan subalgebra, as in the statement), and
the weighted suprema `sup (1 + σ)^r |∂(u) F|` of Wallach 1988, 7.4.10, printed p. 250.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ContDiff ENNReal NNReal TensorProduct

universe u v

namespace RealReductiveGroup

section CoverCalculus

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The inclusion `𝔥 → 𝔤 → 𝔸` as a real linear map. -/
def cartanInclusion : 𝔥 →ₗ[ℝ] 𝔸 :=
  R.lieAlgebra.incl.toLinearMap.comp 𝔥.incl.toLinearMap

theorem cartanInclusion_injective : Function.Injective (R.cartanInclusion 𝔥) := by
  intro a b hab
  exact Subtype.ext (Subtype.ext hab)

/-- **The intersection `𝔥 ∩ ⁰𝔤`**, as a real subspace of `𝔸`: the elements of (the image of)
`𝔥` lying in the Lie algebra `R.zeroGroupLieAlgebra` of `⁰G`. When `𝔥` is a Cartan subalgebra,
as in the statements that use it, this is the Lie algebra of the Cartan subgroup
`H = R.cartanSubgroup 𝔥 ≤ ⁰G`; for an arbitrary Lie subalgebra it is only this
intersection. -/
def cartanZeroLieAlgebra : Submodule ℝ 𝔸 :=
  LinearMap.range (R.cartanInclusion 𝔥) ⊓ R.zeroGroupLieAlgebra

/-- An element of `𝔥 ∩ ⁰𝔤` as an element of `𝔥`. -/
def cartanZeroToCartan : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] 𝔥 :=
  (LinearEquiv.ofInjective (R.cartanInclusion 𝔥)
      (R.cartanInclusion_injective 𝔥)).symm.toLinearMap.comp
    (Submodule.inclusion inf_le_left)

/-- The exponential of `⁰G` on `𝔥 ∩ ⁰𝔤`. -/
def cartanZeroExp (Y : R.cartanZeroLieAlgebra 𝔥) : R.zeroGroup :=
  R.zeroGroupExp ⟨(Y : 𝔸), (Submodule.mem_inf.1 Y.2).2⟩

/-- **The half sum** `ρ = ½ ∑_{α ∈ P} α` of a finite set `P` of functionals. -/
def rhoFunctional (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : 𝔥 →ₗ[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • ∑ α ∈ P, α

/-- **The lifted exponential curve** through `x = (h, z)`:
`Y ↦ (h exp Y, z e^{ρ(Y)}) ∈ ⁰G × ℂ`. For a θ-stable Cartan subalgebra `𝔥`, a positive system
`P` and `x` in the ρ-cover, `exp Y ∈ H` and the curve lies in the ρ-cover, since
`ξ_α(exp Y) = e^{α(Y)}`; for an arbitrary Lie subalgebra `𝔥` neither need hold. -/
def rhoCoverCurve (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (x : R.cartanSubgroup 𝔥 × ℂˣ)
    (Y : R.cartanZeroLieAlgebra 𝔥) : R.zeroGroup × ℂ :=
  ((x.1 : R.zeroGroup) * R.cartanZeroExp 𝔥 Y,
    (x.2 : ℂ) * Complex.exp (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y)))

open Classical in
/-- **Extension by zero** of a function on the ρ-cover to `⁰G × ℂ`, through
`(h, z) ↦ (h, z)`. -/
def rhoCoverExtend (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (F : R.rhoCover 𝔥 P → ℂ)
    (p : R.zeroGroup × ℂ) : ℂ :=
  if hp : ∃ x : R.rhoCover 𝔥 P,
      ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup)),
        (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) = p then
    F hp.choose
  else 0

/-- **Smoothness on a subset `U` of the ρ-cover**: at every `x ∈ U` the function
`Y ↦ F(x · exp~ Y)` on `𝔥 ∩ ⁰𝔤` is smooth at `0`. -/
def IsRhoCoverSmoothOn (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (U : Set (R.rhoCover 𝔥 P))
    (F : R.rhoCover 𝔥 P → ℂ) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞ (fun Y : R.cartanZeroLieAlgebra 𝔥 =>
    R.rhoCoverExtend 𝔥 P F (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) Y)) 0

/-- **The derivative `∂(Y)`** along `Y ∈ 𝔥 ∩ ⁰𝔤`:
`∂(Y)F(x) = d/dt F(x · exp~(tY))` at `t = 0`. For a Cartan subalgebra `𝔥` under connected
real points `H` is commutative, so left and right derivatives agree. -/
def rhoCoverDerivative (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (Y : R.cartanZeroLieAlgebra 𝔥)
    (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P) : ℂ :=
  deriv (fun t : ℝ => R.rhoCoverExtend 𝔥 P F
    (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • Y))) 0

/-- The composition `∂(Y₁) ⋯ ∂(Y_k)` of derivatives for a word `[Y₁, …, Y_k]`; the empty
word gives the identity. For a Cartan subalgebra `𝔥` under connected real points the words
span `U((𝔥 ∩ ⁰𝔤)_ℂ) = S((𝔥 ∩ ⁰𝔤)_ℂ)` over `ℂ`, the invariant differential operators on `H`. -/
def rhoCoverIteratedDerivative (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (word : List (R.cartanZeroLieAlgebra 𝔥)) (F : R.rhoCover 𝔥 P → ℂ) :
    R.rhoCover 𝔥 P → ℂ :=
  word.foldr (R.rhoCoverDerivative 𝔥 P) F

/-- **The Schwartz seminorm on `U`** `sup_{x ∈ U} (1 + σ(h))^r |∂(u) F(x)|` with
`σ = R.cartanLength` and `x = (h, z)` (Wallach 1988, 7.4.10, printed p. 250, writes
`(1 + log ‖h‖)^r`), with value `∞` when unbounded. -/
def rhoCoverSchwartzSeminorm (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (U : Set (R.rhoCover 𝔥 P))
    (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ) (F : R.rhoCover 𝔥 P → ℂ) : ℝ≥0∞ :=
  ⨆ x ∈ U, ENNReal.ofReal
    ((1 + R.cartanLength ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
      ‖R.rhoCoverIteratedDerivative 𝔥 P word F x‖)

end CoverCalculus

section Walls

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **Compact imaginary roots**: imaginary roots whose root space lies in `𝔨_ℂ`, the complex
span of `1 ⊗ 𝔨`. -/
def IsCompactImaginaryCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  R.IsImaginaryCartanRoot 𝔥 α ∧
    R.cartanRootSpace 𝔥 α ≤ Submodule.span ℂ
      (Set.range fun X : R.realKAlgebra => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))

/-- **Noncompact imaginary roots**: imaginary roots whose root space lies in `𝔭_ℂ`, the
complex span of `1 ⊗ 𝔭`. -/
def IsNoncompactImaginaryCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  R.IsImaginaryCartanRoot 𝔥 α ∧
    R.cartanRootSpace 𝔥 α ≤ Submodule.span ℂ
      (Set.range fun X : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))

/-- **The regular points** of the ρ-cover: `ξ_α(h) ≠ 1` for every `α ∈ P`. -/
def rhoCoverRegularSet (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Set (R.rhoCover 𝔥 P) :=
  {x | ∀ α ∈ P,
    ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1}

/-- **The set `H̃''`**: `ξ_α(h) ≠ 1` for every imaginary `α ∈ P` (Wallach 1988, 7.4.10,
printed p. 250, `H''`). -/
def rhoCoverImaginaryRegularSet (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Set (R.rhoCover 𝔥 P) :=
  {x | ∀ α ∈ P, R.IsImaginaryCartanRoot 𝔥 α →
    ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1}

/-- **The set `H̃_{In-reg}`**: `ξ_α(h) ≠ 1` for every noncompact imaginary `α ∈ P` (Bouaziz
1994, §3.2, printed p. 579, `H_{In-reg}`). -/
def rhoCoverNoncompactRegularSet (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Set (R.rhoCover 𝔥 P) :=
  {x | ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
    ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1}

/-- **Conjugate positive systems**: `P' = g · P = {α ∘ Ad(g)⁻¹ : α ∈ P}`, written without
inverting `Ad(g)` on `𝔥`: `α' ∈ P'` exactly when `α'(Ad(g) Y') = β(Y')` for some `β ∈ P`. -/
def IsConjugatePositiveSystem (g : R.zeroGroup) (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) : Prop :=
  ∀ α : 𝔥 →ₗ[ℝ] ℂ, α ∈ P' ↔ ∃ β ∈ P, ∀ Y Y' : 𝔥,
    (Y : R.lieAlgebra) = R.adjoint (g : G) (Y' : R.lieAlgebra) → α Y = β Y'

open Classical in
/-- **The imaginary signature** `ε_I = (−1)^{#{α ∈ P' \ P imaginary}}`; for `P' = g · P` this
is Bouaziz's `ε_I(g)` (Bouaziz 1994, §3.3, (*), printed p. 581). -/
def imaginarySignature (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) : ℂ :=
  (-1) ^ ((P' \ P).filter (R.IsImaginaryCartanRoot 𝔥)).card

open Classical in
/-- **The sign of the real and complex roots** in the comparison of two positive systems:
`(−1)^{#{α ∈ P' \ P complex}} ∏_{α ∈ P' \ P real} sign ξ_α(h)`. -/
def realComplexSign (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥) : ℂ :=
  (-1) ^ ((P' \ P).filter
      (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α)).card *
    ∏ α ∈ (P' \ P).filter (R.IsRealCartanRoot 𝔥),
      (((SignType.sign ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ).re : SignType) : ℝ) : ℂ)

end Walls

end RealReductiveGroup

open RealReductiveGroup

/-- **Regularity of the invariant integral** (Wallach 1988, 7.4.6, printed p. 247, and
7.4.8–7.4.10, printed pp. 248–250; Bouaziz 1994, §3.2, conditions I1–I4, printed
pp. 579–580, and §3.3, (*), printed p. 581). Let `R` have connected real points, `𝔥` a
θ-stable Cartan subalgebra with Cartan subgroup `H`, `P` a positive system, `ν` a measure on
`H\⁰G` compatible with Haar measures on `⁰G` and `H`, and `F_f = R.invariantIntegral 𝔥 P ν f`.
For `f` in the Schwartz space `𝒞(⁰G)`:
(a) the orbital integral converges absolutely at the regular points; `F_f` extends from the
regular points to a smooth function on `H̃''`, and for every derivative and weight a fixed
finite sum of Schwartz seminorms of `f` bounds the seminorm on `H̃''` of every such extension;
(b) `F_f` has compact support when `f` has;
(c) `F_f` extends smoothly to `H̃_{In-reg}`, across the walls of the compact imaginary roots;
the imaginary signature `ε_I` is `1` for `g ∈ H`; for `g` in the normalizer of `H` and
`P' = g · P`, `ε_I` does not depend on `P`, `F_f^P(g⁻¹ h g, z) = F_f^{P'}(h, z)` on the
ρ-cover of `P'`, and `F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(x')` for the point `x'` of the ρ-cover
of `P` that corresponds to `x = (h, z)` (`rhoCoverTransfer`). -/
def InvariantIntegralRegularityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      -- (a) absolute convergence at the regular points
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
          Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
            ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) f) ν) ∧
      -- (a) a smooth extension to `H̃''`
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
      -- (a) Schwartz bounds: continuity of `f ↦ F_f` from `𝒞(⁰G)` to `𝒞(H̃'')`
      (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
            ∀ E : R.rhoCover 𝔥 P → ℂ,
              R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E →
              (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
              R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) word r E ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f) ∧
      -- (b) compact support
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → HasCompactSupport f →
        HasCompactSupport (R.invariantIntegral 𝔥 P ν f)) ∧
      -- (c) smoothness across the walls of the compact imaginary roots
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
      -- (c) the imaginary signature is trivial on `H`
      (∀ g : R.zeroGroup, g ∈ R.cartanSubgroup 𝔥 →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          R.imaginarySignature 𝔥 P P' = 1) ∧
      -- (c) the normalizer of `H` and the imaginary signature
      (∀ g : R.zeroGroup, g ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          (∀ Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Q →
            R.IsConjugatePositiveSystem 𝔥 g Q Q' →
              R.imaginarySignature 𝔥 Q Q' = R.imaginarySignature 𝔥 P P') ∧
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → ∀ x : R.rhoCover 𝔥 P',
            R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                (g⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * g,
                  (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
              R.invariantIntegral 𝔥 P' ν f x ∧
            R.invariantIntegral 𝔥 P' ν f x =
              R.imaginarySignature 𝔥 P P' *
                R.realComplexSign 𝔥 P P' (x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
                R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                  (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).1 :
                      R.zeroGroup),
                    (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)))

end Langlands.RealReductive

end
