import Langlands.BruhatTits.Cartan.CentralizerValuation
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.Geometry.Building.FiniteRealTorusSpace
import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Projection of character functionals to the fixed center -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace BruhatTits.Cartan

universe u

/-- The vector realizing the orbit average of a height functional.
The period applies to the character group of the reductive group. -/
structure FixedCentralProjection {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (θ : G ≅ G) (σ : T ≅ T) (d : ℕ) where
  project : (rationalCharacters G →+ ℝ) →ₗ[ℝ] V T
  central : ∀ l, project l ∈ relativeCentralDirections i
  fixed : ∀ l, cocharacterRealCongr σ (project l) = project l
  average : ∀ l χ, (d : ℝ) * restrictionEvaluation i (project l) χ =
    ∑ j ∈ Finset.range d, l ((characterRestrict θ.hom)^[j] χ)
  evaluate : ∀ l (χ : Weighted.FixedCharacter θ), restrictionEvaluation i (project l) χ.val = l χ.val
  retract : ∀ x ∈ relativeCentralDirections i, cocharacterRealCongr σ x = x →
    project (restrictionEvaluation i x) = x

/-- A torus action induced by an inner correction of the twist yields a
projection and a kernel test in every Weyl-invariant Euclidean metric. -/
def FixedCentralProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G), IsConnectedReductive G → ∀ hi : IsMaximalSplitTorus i,
    haveI := hi.isSplitSubtorus.mono
    ∀ (θ : G ≅ G) (σ : T ≅ T) (g : Over.mk (𝟙 _) ⟶ G.X),
      i ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ i →
    ∀ d : ℕ, 0 < d → (∀ χ, (characterRestrict θ.hom)^[d] χ = χ) →
      Nonempty (FixedCentralProjection i θ σ d) ∧
      ∀ {n : ℕ} (e : V T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
        (∀ (w : normalizerPoints i) x y,
          ⟪e (normalizerAction i w x), e (normalizerAction i w y)⟫ = ⟪e x, e y⟫) →
        ∀ x, cocharacterRealCongr σ x = x →
          ((∀ χ : Weighted.FixedCharacter θ, restrictionEvaluation i x χ.val = 0) ↔
           ∀ y ∈ relativeCentralDirections i, cocharacterRealCongr σ y = y → ⟪e y, e x⟫ = 0)

#check FixedCentralProjectionStatement

end Langlands.Stabilization.Local.WeightedPadic
