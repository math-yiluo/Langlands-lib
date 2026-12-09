import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Twisted Euler–Poincaré functions on `GL_n(ℂ)` with their twisted orbital integrals

For `GL_n(ℂ)`, the involution `θ(g) = σ(g)⁻¹` of a Hermitian form `σ(X) = J X* J` and a
finite-dimensional representation `F` extended by `θ_F` to `GL_n(ℂ) ⋊ ⟨θ⟩`, there is one
smooth bi-`U(n)`-finite function `φ` supported in a given neighbourhood of `U(n)` whose
twisted traces are the twisted Euler–Poincaré numbers `ep(θ, ρ ⊗ F)` (Labesse 1991,
Proposition 12), whose twisted orbital integrals vanish at the `θ`-regular `δ` with
non-elliptic norm, and whose twisted orbital integral at a `θ`-regular `δ` with elliptic norm
is `tr(F(δ) θ_F)` for the twisted centralizer measure of mass one (Clozel–Labesse 2011,
Lemma 3.2 and Proposition 3.3, with Theorem 5.1 for `F = E ⊗ E`; Clozel–Labesse 1999,
Théorème A.1.1, is the earlier form for trivial coefficients).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula MeasureTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

universe w w₂

/-- **Twisted Euler–Poincaré functions on `GL_n(ℂ)`** (the case `GL_n(ℂ)` of the Lefschetz
functions, with twisted orbital integrals). Let `σ(X) = J X* J` with `J` Hermitian, `θ(g) =
σ(g)⁻¹` (`σ.inverseUnits`), and `R` the structure of linear real reductive group of
`GL_n(ℂ) = (Unit → M_n(ℂ))ˣ` with `toUnits` the identity and `†` the conjugate transpose, so
that `K = U(n)`; `dθ` is the complexified differential `X ↦ -σ(X)`. Let `F` be a
finite-dimensional continuous representation with Harish-Chandra module `(ρF, dF)`, `θ_F`
with `θ_F F(g) = F(θ g) θ_F`, `θ_F² = 1`, `μG` a Haar measure and `W` a neighbourhood of
`U(n)`. There is a test function `φ`, bi-`U(n)`-finite, supported in `W`, with
(i) `tr(ρ(φ) I) = ep(θ, ρ ⊗ F; I, θ_F)` for every admissible `ρ` of finite length and every
intertwiner `I` of `ρ` with `ρ ∘ θ` with `I² = 1`;
(ii) twisted orbital integral `0` at every `δ` with `N δ = δ θ(δ)` regular and not elliptic;
(iii) `m · O_{δθ}(φ) = tr(F(δ) θ_F)` at every `δ` with `N δ` regular and elliptic, `m` the total
mass of the twisted centralizer measure. -/
def TwistedEulerPoincareFunctionStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)), (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space),
    (∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (μG : Measure (ComplexGroup n)), μG.IsHaarMeasure →
  ∀ W ∈ nhdsSet ((compactInvolution n).unitary : Set (ComplexGroup n)),
  ∃ φ : ComplexGroup n → ℂ,
    IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    IsBiFinite (compactInvolution n).unitary φ ∧ tsupport φ ⊆ W ∧
    (∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)),
      IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
        (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space),
        (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
        I ∘L I = ContinuousLinearMap.id ℂ V.Space →
      ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
        (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
      ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
        HasTrace V.action μG φ I e) ∧
    (∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → ¬ IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ = 0) ∧
    (∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
      ((O.centralizer Set.univ).toReal : ℂ) *
          twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ =
        LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap)

end Langlands.RealReductive
