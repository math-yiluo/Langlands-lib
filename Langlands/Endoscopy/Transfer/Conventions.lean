import Langlands.Endoscopy.Transfer.Matching

/-! # Change of normalization in the matching identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
namespace Langlands.Endoscopy.Transfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u

/-- Evaluations of the three non-discriminant terms on the set of related pairs. -/
structure FactorTerms (P : Type u) where
  newI : P → ℂˣ
  II : P → ℂˣ
  III : P → ℂˣ

/-- Classical pairing, KS (2012), (5.4.1), with the discriminant omitted. -/
def FactorTerms.prime {P : Type u} (B : FactorTerms P) (z : P) : ℂˣ :=
  (B.newI z * B.III z)⁻¹ * B.II z

/-- Renormalized pairing, KS (2012), (5.3.1), with the discriminant omitted. -/
def FactorTerms.renormalized {P : Type u} (B : FactorTerms P) (z : P) : ℂˣ :=
  B.newI z * (B.II z)⁻¹ * B.III z

section Definitions
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  (N : NormData α θ) (D : Source α) (S : Stable E)

/-- Change only the character of the source. -/
def inverseSource : Source α where
  __ := D
  ω := D.ω⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact D.continuous.inv₀ (fun x => (D.ω x).ne_zero)

/-- Change only the character of the auxiliary test space. -/
def inverseStable : Stable E where
  __ := S
  χ := S.χ⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact S.continuous.inv₀ (fun c => (S.χ c).ne_zero)

/-- Transformation law on the extension by zero of a non-discriminant factor. -/
def FactorLaw (b : N.Pairs E → ℂˣ) : Prop :=
  ∀ (δ ε : Regular φ) (c : rationalPoints E.C.toGrp),
    geometricConjugate φ (E.includeCenter c * δ.val) ε.val →
    ∀ (x : rationalPoints G) (p : rationalPoints G),
      N.extend E b ε ((rationalTwist α).conj x p) =
        ((S.χ c)⁻¹ : ℂˣ).val * (D.ω x : ℂ) * N.extend E b δ p

/-- Raw factor for a supplied absolute scalar, with zero extension. -/
def coefficient (E : Auxiliary θ φ) (b : N.Pairs E → ℂˣ) (e : ℂˣ)
    (δ : Regular φ) (p : Regular α) : ℂ :=
  (e : ℂ) * N.extend E b δ p.val * deltaIV α E δ p

/-- Use scalar one for the base product, or the Whittaker epsilon factor. -/
def MatchesPrime (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ) : Prop :=
  MatchesWith N D S (coefficient N E B.prime e) f g

/-- The auxiliary test now has the opposite central character. -/
def MatchesD (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace (inverseStable S).χ) : Prop :=
  MatchesWith N (inverseSource D) (inverseStable S) (coefficient N E B.renormalized e) f g

/-- Weights allowing complex conjugation to account for nonunitary values.
In the unitary case both functions can be one. -/
def CompatibleWeights (B : FactorTerms (N.Pairs E))
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ) : Prop :=
  IsLocallyConstant a ∧ IsLocallyConstant v ∧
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
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : FactorTerms (N.Pairs E)),
    (∀ z, B.renormalized z = (B.prime z)⁻¹) ∧
    (FactorLaw N D S B.prime ↔ FactorLaw N (inverseSource D) (inverseStable S) B.renormalized) ∧
    (∀ (e : ℂˣ) (δ : Regular φ) (p : Regular α),
      coefficient N E B.renormalized e δ p =
        (N.extend E B.prime δ p.val)⁻¹ ^ 2 * coefficient N E B.prime e δ p) ∧
    (∀ (e : ℂˣ) (f : SchwartzBruhat (rationalPoints G)),
      (∀ g : E.testSpace S.χ, MatchesPrime N D S B 1 f g ↔
        MatchesPrime N D S B e f ((e : ℂ) • g)) ∧
      (∀ g : E.testSpace (inverseStable S).χ, MatchesD N D S B 1 f g ↔
        MatchesD N D S B e f ((e : ℂ) • g))) ∧
    ((∀ x, (D.ω x : ℂ) * conj (D.ω x : ℂ) = 1) →
      (∀ c, (S.χ c : ℂ) * conj (S.χ c : ℂ) = 1) →
      (∀ z, (B.prime z : ℂ) * conj (B.prime z : ℂ) = 1) →
      CompatibleWeights N D S B 1 1) ∧
    ∀ (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ),
      CompatibleWeights N D S B a v → ∀ e : ℂˣ,
      (∃ (L : SchwartzBruhat (rationalPoints G) ≃ SchwartzBruhat (rationalPoints G))
          (M : E.testSpace S.χ ≃ E.testSpace (inverseStable S).χ),
        (∀ f x, L f x = (a x : ℂ) * conj (f x)) ∧
        (∀ g y, (M g).val y = ((e : ℂ) / conj (e : ℂ)) * (v y : ℂ) * conj (g.val y)) ∧
        ∀ f g, MatchesPrime N D S B e f g ↔ MatchesD N D S B e (L f) (M g)) ∧
      ((∀ f, ∃ g, MatchesPrime N D S B e f g) ↔ (∀ f, ∃ g, MatchesD N D S B e f g))

end Langlands.Endoscopy.Transfer
