import Langlands.Representation.RealReductive.Representation
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Association of Euler–Poincaré functions of `U(p, q)` and twisted Lefschetz functions of `GL_n(ℂ)`

Let `U = U(p, q)` be the unitary group of `J = diag(1, …, 1, -1, …, -1)` (`p` entries `1`),
`θ(g) = (J g* J)⁻¹` on `GL_n(ℂ)`, `ξ_U` an irreducible finite-dimensional representation of `U`
of highest weight `κ`, and `F` the irreducible representation of `GL_n(ℂ)` of highest weight
`(κ, -w₀κ)` with an extension `θ_F`, `θ_F² = 1`. Then there is a sign `ε` with
`tr(F(δ) θ_F) = ε tr ξ_U(γ)` whenever `N δ` is conjugate to a point `γ` of `U`, and for every
continuous compactly supported function `φ^EP` on `GL_n(ℂ)` with the twisted orbital integrals of
a twisted Lefschetz function for `(F, θ_F)` and every continuous compactly supported function
`f^EP` on `U` with the orbital integrals of an Euler–Poincaré function for `ξ_U`, the functions
`φ = ε (-1)^{pq} 2^{-n} φ^EP` and `f = (-1)^{pq} binom(n, p)⁻¹ f^EP` are associated, and the
twisted orbital integrals of `φ` are constant on stable twisted classes with elliptic norm, equal
to `2^{-n}` times the stable sum. Only orbital integrals are assumed and concluded; no trace of
`φ` or `f` enters.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean Langlands.TraceFormula
  MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

universe w₂

/-- **Association of Euler–Poincaré functions of `U(p, q)` and twisted Lefschetz functions of
`GL_n(ℂ)`** (Clozel 1991, (3.19), (4.15) and p. 125, with the twisted orbital integrals of
Lefschetz functions of Clozel–Labesse 1999, Théorème A.1.1, printed pp. 120–121, and the class
counts of pp. 120–123). Let `p ≤ n`, `q = n - p`, `N = binom(n, p)`, `σ(X) = J X* J` with
`J = signatureMatrix n p = diag(1, …, 1, -1, …, -1)`, `U = σ.unitary = U(p, q)` and
`θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), with norm `N δ = δ θ(δ)` (`σ.twistedNorm`). Let `(ξK, ξ)` be an
irreducible finite-dimensional representation of `U` whose differential has highest weight `κ`,
and `F` a finite-dimensional continuous representation of `GL_n(ℂ)` whose differential, as a
representation `ξF` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, is irreducible of highest weight `(κ, -w₀κ)`, with an
operator `θ_F`, `θ_F F(g) = F(θ g) θ_F`, `θ_F² = 1`. Then there is `ε ∈ {1, -1}` such that
(0) `tr(F(δ) θ_F) = ε tr ξK(γ)` whenever `N δ` is conjugate to `γ ∈ U`; and for all Haar
measures `μG`, `μU`, every continuous compactly supported `φ^EP` on `GL_n(ℂ)` whose twisted
orbital integrals
vanish at the `θ`-regular `δ` with non-elliptic norm and satisfy `m · O_{δθ}(φ^EP) = tr(F(δ) θ_F)`
at the `θ`-regular `δ` with elliptic norm, and every continuous compactly supported `f^EP` on `U`
whose orbital integrals vanish at the regular non-elliptic `γ` and satisfy `m · O_γ(f^EP) = tr ξK(γ)` at the
regular elliptic `γ` (`m` the total mass of the centralizer measure), the functions
`φ = ε (-1)^{pq} 2^{-n} φ^EP` and `f = (-1)^{pq} N⁻¹ f^EP` satisfy
(1) `IsAssociated σ μG μU φ f`;
(2) `HasEllipticTwistedOrbitalIntegrals σ μG φ`;
(3) at a `θ`-regular `δ` with elliptic norm, `O_{δθ}(φ) = 2^{-n} SO_{δθ}(φ)` for orbit measures of
a common trace-form density. -/
def UnitaryEulerPoincareAssociationStatement (n : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ n →
  ∀ σ : AlgebraInvolution ℝ (MatrixAlgebra n),
    (∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) →
  ∀ κ : Fin n → ℤ,
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W),
    FiniteDimensional ℂ W → IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun _ => κ) → IsUnitaryDifferential σ ξK ξ →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ξF : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space),
    IsIrreducibleLieRepresentation ξF →
    IsHarrisUnitaryHighestWeight ξF (fun b => baseChangeWeight κ (!b)) →
    (∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξF (complexification X) x) 0) →
  ∀ θF : F.Space →L[ℂ] F.Space,
    (∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    (∀ (δ : ComplexGroup n) (γ : σ.unitary), IsConj (σ.twistedNorm δ) (γ : ComplexGroup n) →
      LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap =
        ε * LinearMap.trace ℂ W (ξK γ)) ∧
    ∀ (μG : Measure (ComplexGroup n)) (μU : Measure σ.unitary),
      μG.IsHaarMeasure → μU.IsHaarMeasure →
    ∀ (φEP : ComplexGroup n → ℂ) (fEP : σ.unitary → ℂ),
      Continuous φEP → HasCompactSupport φEP → Continuous fEP → HasCompactSupport fEP →
      (∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
        ¬ IsElliptic (σ.twistedNorm δ) →
        ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        twistedOrbitalIntegral σ.inverseUnits δ O.quotient φEP = 0) →
      (∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
        IsElliptic (σ.twistedNorm δ) →
        ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        ((O.centralizer Set.univ).toReal : ℂ) *
            twistedOrbitalIntegral σ.inverseUnits δ O.quotient φEP =
          LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap) →
      (∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        ¬ IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        orbitalIntegral γ O.quotient fEP = 0) →
      (∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        ((O.centralizer Set.univ).toReal : ℂ) * orbitalIntegral γ O.quotient fEP =
          LinearMap.trace ℂ W (ξK γ)) →
      let φ : ComplexGroup n → ℂ := fun g =>
        ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹ * φEP g
      let f : σ.unitary → ℂ := fun u => (-1 : ℂ) ^ (p * (n - p)) / (n.choose p : ℂ) * fEP u
      IsAssociated σ μG μU φ f ∧ HasEllipticTwistedOrbitalIntegrals σ μG φ ∧
        ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
          IsElliptic (σ.twistedNorm δ) →
          ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
            (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c)
            (M : TwistedStableClass σ μG δ c),
          twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ =
            ((2 : ℂ) ^ n)⁻¹ * M.stableOrbitalIntegral φ

end Langlands.RealReductive
