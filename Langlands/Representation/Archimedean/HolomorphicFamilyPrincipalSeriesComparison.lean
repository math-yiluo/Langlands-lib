import Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension
import Langlands.Representation.RealReductive.Instances.GeneralLinear

/-! # Comparison with the principal-series Banach extension -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open scoped Manifold ContDiff Matrix.Norms.Operator

universe uE

section Comparison

variable (F : Type) [RCLike F] (r : ℕ)
  [IsModuleTopology ℝ (Matrix (Fin r) (Fin r) F)]
  {R : RealReductiveGroup (Matrix (Fin r) (Fin r) F) (Langlands.GeneralLinear r F)}
  (P : ParabolicPair R)

local notation "G" => Langlands.GeneralLinear r F

/-- The standard upper triangular minimal parabolic has real diagonal split part
and a decreasing diagonal regular element. -/
def IsStandardGLMinimalParabolicPair : Prop :=
  (∀ X : Matrix (Fin r) (Fin r) F, X ∈ P.splitPart ↔
    ∃ d : Fin r → ℝ, X = Matrix.diagonal (fun i => algebraMap ℝ F (d i))) ∧
  ∀ i j : Fin r, i < j → RCLike.re (P.regular j j) < RCLike.re (P.regular i i)

variable (σ : P.coverM (MonoidHom.id (Langlands.GeneralLinear r F)) →* (ℂ →L[ℂ] ℂ))

/-- The character at position `i` uses `σ` on the unit phase at that position and
the exponential of `ν` on the corresponding diagonal logarithm. -/
def IsGLPrincipalSeriesParameter (ν : P.ComplexDual) (χ : ℕ → Fˣ → ℂ) : Prop :=
  ∀ (i : Fin r) (z : Fˣ), ∃ (m : P.coverM (MonoidHom.id G)) (X : P.splitPart),
    ((m.val : G) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal (Function.update (fun _ => 1) i ((z : F) / algebraMap ℝ F ‖(z : F)‖)) ∧
    X.val = Matrix.diagonal
      (Function.update (fun _ => 0) i (algebraMap ℝ F (Real.log ‖(z : F)‖))) ∧
    χ (i : ℕ) z = σ m 1 * Complex.exp (ν X)

/-- The inverse of the group argument changes right covariance of induced
sections to the left covariance used by the Library's principal series. -/
def IsGLPrincipalSeriesCompactTransport (ν : P.ComplexDual) (χ : ℕ → Fˣ → ℂ)
    (A : principalSeries F r χ ≃ₗ[ℂ] InducedFamilyCompactPicture (MonoidHom.id G) P σ) : Prop :=
  ∀ h : principalSeries F r χ, ∃ s : P.inducedSmooth (MonoidHom.id G) σ ν,
    RealizesInducedFamilyVector (MonoidHom.id G) P σ s (A h) ∧ ∀ g : G, s.val g = h.val g⁻¹

/-- A family lifting transported to the normalized principal series has the
single-parameter Banach extension properties, with a derivative bound uniform on
each compact subset of its parameter domain. -/
def GLPrincipalSeriesHolomorphicFamilyAgreement : Prop :=
  IsStandardGLMinimalParabolicPair F r P →
  IsContinuousRepresentation σ →
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)),
    IsContinuousRepresentation π →
    ∀ (Ω : Set P.ComplexDual)
      (T : P.ComplexDual → inducedFamilyKFinite (MonoidHom.id G) P σ →ₗ[ℂ]
        DerivativeSmoothVectors (matrixModel F r) π),
      IsOpen Ω →
      (∀ ν ∈ Ω, IsCompactFamilyIntertwinerAt (MonoidHom.id G) P σ (matrixModel F r) π ν (T ν)) →
      (∀ v, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => T ν v) Ω) →
      ∃ (χ : P.ComplexDual → ℕ → Fˣ → ℂ)
        (A : ∀ ν, principalSeries F r (χ ν) ≃ₗ[ℂ] InducedFamilyCompactPicture (MonoidHom.id G) P σ)
        (AK : ∀ ν, kFiniteFunctions (principalSeries F r (χ ν)) (unitaryCompact F r) ≃ₗ[ℂ]
          inducedFamilyKFinite (MonoidHom.id G) P σ)
        (S : P.ComplexDual → InducedFamilyCompactPicture (MonoidHom.id G) P σ →L[ℂ]
          DerivativeSmoothVectors (matrixModel F r) π),
        let B := fun ν =>
          (DerivativeSmoothVectors.derivativeCLM (matrixModel F r) π []).toLinearMap.comp
            ((S ν).toLinearMap.comp (A ν).toLinearMap)
        (∀ ν, IsGLPrincipalSeriesParameter F r P σ ν (χ ν) ∧
          IsGLPrincipalSeriesCompactTransport F r P σ ν (χ ν) (A ν) ∧
          ∀ w : kFiniteFunctions (principalSeries F r (χ ν)) (unitaryCompact F r),
            A ν ⟨w, w.property.1⟩ = (AK ν w).val) ∧
        (∀ v, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => S ν v) Ω) ∧
        ContinuousOn (fun νv : P.ComplexDual × InducedFamilyCompactPicture (MonoidHom.id G) P σ =>
          S νv.1 νv.2) (Ω ×ˢ Set.univ) ∧
        (∀ ν ∈ Ω,
          IsExtendedCompactIntertwinerAt (MonoidHom.id G) P σ (matrixModel F r) π ν (T ν) (S ν) ∧
          IsSmoothGKIntertwiner F r π (principalSeriesRep F r (χ ν))
            (principalSeriesLie F r (χ ν)) ((T ν).comp (AK ν).toLinearMap) ∧
          (∀ w : kFiniteFunctions (principalSeries F r (χ ν)) (unitaryCompact F r),
            B ν ⟨w, w.property.1⟩ =
              DerivativeSmoothVectors.derivativeCLM (matrixModel F r) π [] (T ν (AK ν w))) ∧
          ∀ (g : G) (h h' : principalSeries F r (χ ν)),
            h'.val = Whittaker.rightTranslation ℂ G g h.val → B ν h' = π g (B ν h)) ∧
        ∀ Q : Set P.ComplexDual, IsCompact Q → Q ⊆ Ω →
          ∃ (words : Finset (List (Matrix (Fin r) (Fin r) F))) (C : ℝ),
            ∀ ν ∈ Q, ∀ (h : principalSeries F r (χ ν)) (b : ℝ),
              (∀ Xs ∈ words, ∀ k ∈ unitaryCompact F r,
                ‖Langlands.NormalizedIntertwining.Archimedean.iteratedRightDerivative F Xs
                  h.val k‖ ≤ b) →
              ‖B ν h‖ ≤ C * b

end Comparison

/-- The compact-uniform comparison for the standard minimal parabolics of
`GL_r(ℝ)` and `GL_r(ℂ)`. -/
def PrincipalSeriesHolomorphicFamilyAgreementStatement : Prop :=
  (∀ (r : ℕ) (P : ParabolicPair (glReal r))
    (σ : P.coverM (MonoidHom.id _) →* (ℂ →L[ℂ] ℂ)),
    GLPrincipalSeriesHolomorphicFamilyAgreement.{uE} ℝ r P σ) ∧
  ∀ (r : ℕ) (P : ParabolicPair (glComplex r))
    (σ : P.coverM (MonoidHom.id _) →* (ℂ →L[ℂ] ℂ)),
    GLPrincipalSeriesHolomorphicFamilyAgreement.{uE} ℂ r P σ

end Langlands.Archimedean
