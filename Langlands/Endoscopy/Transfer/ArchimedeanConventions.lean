import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.Endoscopy.Transfer.Conventions

/-! # Change of normalization for archimedean matching -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold ComplexConjugate
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

section Definitions
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  (N : NormData α θ) (D : SourceData α) (S : StableData E)

/-- Change only the character of the source. -/
def inverseSource : SourceData α where
  __ := D
  «ω» := D.ω⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact D.continuous.inv₀ (fun x => (D.ω x).ne_zero)

/-- Change only the character of the auxiliary test space. -/
def inverseStable : StableData E where
  __ := S
  χ := S.χ⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact S.continuous.inv₀ (fun c => (S.χ c).ne_zero)

/-- Apply an absolute scalar to the non-discriminant factor. -/
def scaled (E : Auxiliary θ φ) (b : N.Pairs E → ℂˣ) (e : ℂˣ) : N.Pairs E → ℂˣ :=
  fun z => e * b z

/-- Scalar and discriminant included, zero off the related locus. -/
def coefficient (E : Auxiliary θ φ) (b : N.Pairs E → ℂˣ) (e : ℂˣ)
    (δ : Regular φ) (p : Regular α) : ℂ := rawFactor N (scaled N E b e) δ p

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]

/-- Matching for the classical pairing with an absolute scalar. -/
def MatchesPrime (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : auxiliaryTests S W) : Prop :=
  Matches N D S (scaled N E B.prime e) f g

/-- Matching for the renormalized pairing with the opposite characters. -/
def MatchesD (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (g : auxiliaryTests (inverseStable S) W) : Prop :=
  Matches N (inverseSource D) (inverseStable S) (scaled N E B.renormalized e) f g

variable (V W)

/-- Weights allowing complex conjugation to account for nonunitary values.
In the unitary case both functions can be one. -/
def CompatibleWeights (B : FactorTerms (N.Pairs E))
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ) : Prop :=
  ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => (a x : ℂ)) ∧
  ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (v y : ℂ)) ∧
  (∀ (x : rationalPoints G) (p : Regular α),
    (a ((rationalTwist α).conj x p.val) : ℂ) =
      (D.ω x : ℂ) * conj (D.ω x : ℂ) * (a p.val : ℂ)) ∧
  (∀ (c : rationalPoints E.C.toGrp) (y : rationalPoints J),
    (v (E.includeCenter c * y) : ℂ) = (S.χ c : ℂ) * conj (S.χ c : ℂ) * (v y : ℂ)) ∧
  (∀ (δ : Regular φ) (y : rationalPoints J), geometricConjugate φ δ.val y → v y = v δ.val) ∧
  ∀ z : N.Pairs E, (a z.val.2 : ℂ) = (v z.val.1.val : ℂ) *
    ((B.prime z : ℂ) * conj (B.prime z : ℂ))

end Definitions

/-- Switching the pairing, scaling the target test, and comparing matching
by weighted conjugation where the absolute values can be absorbed in the tests. -/
def ConventionsStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : SourceData α)
    (E : Auxiliary θ φ) (S : StableData E) (B : FactorTerms (N.Pairs E)),
    (∀ z, B.renormalized z = (B.prime z)⁻¹) ∧
    (FactorLaw N D S B.prime ↔ FactorLaw N (inverseSource D) (inverseStable S) B.renormalized) ∧
    (∀ (b : N.Pairs E → ℂˣ) (e : ℂˣ) (δ : Regular φ) (p : Regular α),
      (Real.sqrt (absF N.det) : ℂ) * coefficient N E b e δ p =
        (e : ℂ) * N.extend E b δ p.val *
          (Real.sqrt (absF (movingDet (adjointDifferential α p.val))) / (targetRoot δ : ℂ))) ∧
    (∀ (e : ℂˣ) (δ : Regular φ) (p : Regular α),
      coefficient N E B.renormalized e δ p =
        (N.extend E B.prime δ p.val)⁻¹ ^ 2 * coefficient N E B.prime e δ p) ∧
    (∀ (e : ℂˣ) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      (∀ g : auxiliaryTests S W, MatchesPrime N D S B 1 f g ↔
        MatchesPrime N D S B e f ((e : ℂ) • g)) ∧
      (∀ g : auxiliaryTests (inverseStable S) W, MatchesD N D S B 1 f g ↔
        MatchesD N D S B e f ((e : ℂ) • g))) ∧
    ((∀ x, (D.ω x : ℂ) * conj (D.ω x : ℂ) = 1) →
      (∀ c, (S.χ c : ℂ) * conj (S.χ c : ℂ) = 1) →
      (∀ z, (B.prime z : ℂ) * conj (B.prime z : ℂ) = 1) →
      CompatibleWeights N D S V W B 1 1) ∧
    ∀ (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ),
      CompatibleWeights N D S V W B a v → ∀ e : ℂˣ,
      (∃ (L : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ≃
            ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
          (M : auxiliaryTests S W ≃ auxiliaryTests (inverseStable S) W),
        (∀ f x, (L f).val x = (a x : ℂ) * conj (f.val x)) ∧
        (∀ g y, (M g).val y = ((e : ℂ) / conj (e : ℂ)) * (v y : ℂ) * conj (g.val y)) ∧
        ∀ f g, MatchesPrime N D S B e f g ↔ MatchesD N D S B e (L f) (M g)) ∧
      ((∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
          ∃ g : auxiliaryTests S W, MatchesPrime N D S B e f g) ↔
        (∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
          ∃ g : auxiliaryTests (inverseStable S) W, MatchesD N D S B e f g))

end Langlands.Endoscopy.Transfer.Archimedean
