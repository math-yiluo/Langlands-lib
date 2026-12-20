import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.Weighted.RegularSupport

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ) (E : Auxiliary θ φ)

namespace NormData

/-- Strong ambient regularity of the projected point does not require a rational match. -/
def rows : Set (Regular φ) := {δ | N.Strong (E.project δ.val)}

/-- All rational matches, before division by rational conjugacy. -/
def locus (δ : Regular φ) : Set (rationalPoints G) :=
  {p | δ ∈ N.rows E ∧ Nonempty (RegularModel α p) ∧ N.Related (E.project δ.val) p}

abbrev Pairs := {z : Regular φ × rationalPoints G // z.2 ∈ N.locus E z.1}

/-- One representative of each rational orbit in the row, possibly none. -/
structure Representatives (δ : Regular φ) where
  reps : Finset (Regular α)
  classes : Weighted.MatchingRepresentatives (rationalTwist α) ⊤ (N.locus E δ)
    (fun p : ↥reps => p.val.val)

/-- Extension by zero away from the matching locus. -/
def extend (Δ : N.Pairs E → ℂˣ) (δ : Regular φ) (p : rationalPoints G) : ℂ := by
  classical
  exact if h : p ∈ N.locus E δ then (Δ ⟨(δ, p), h⟩ : ℂ) else 0

end NormData

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (D : Source α) {E : Auxiliary θ φ} (S : Stable E)

/-- Conjugation transports the source neutral Haar measures. -/
def Source.Coherent : Prop := ∀ (p q : Regular α) (g : rationalPoints G),
  (rationalTwist α).conj g p.val = q.val →
  ∃ e : neutralPoints (D.model p).i ≃ₜ* neutralPoints (D.model q).i,
    (∀ a, (e a).val = g⁻¹ * a.val * g) ∧ MeasurePreserving e (D.neutral p).dh (D.neutral q).dh

/-- The map between the two neutral centralizers is the restriction of ξ in a
common geometric diagram. Haar measures agree on a neighborhood of the identity. -/
def NormData.LocalTransfer (δ : Regular φ) (p : Regular α) : Prop :=
  let b := toAlgebraicClosure F
  let C := N.chart
  ∃ (f : neutralPoints (D.model p).i →* neutralPoints (S.projection δ).i), ∃ t x y,
    (rationalTwist ((GroupScheme.baseChange b).mapIso α)).conj x (C.sourceT t * C.e) =
      baseChangeBasePoint b G p.val ∧
    (rationalTwist ((GroupScheme.baseChange b).mapIso θ)).conj y (C.targetT (C.ξPoints t) * C.e') =
      baseChangeBasePoint b H (E.project δ.val) ∧
    (∀ h : neutralPoints (D.model p).i, ∃ s, x * baseChangeBasePoint b G h.val * x⁻¹ = C.sourceT s ∧
      y * baseChangeBasePoint b H (f h).val * y⁻¹ = C.targetT (C.ξPoints s)) ∧
    Finite f.ker ∧ Continuous f ∧ IsOpenMap f ∧
    ∃ U, IsOpen U ∧ 1 ∈ U ∧ Set.InjOn f U ∧
      MeasurePreserving f ((D.neutral p).dh.restrict U) ((S.measures δ).dh.restrict (f '' U))

/-- Source and auxiliary measures for all matching pairs. -/
structure NormData.CompatibleMeasures : Prop where
  source : D.Coherent
  target : S.Coherent
  transfer : ∀ δ (p : Regular α), p.val ∈ N.locus E δ → N.LocalTransfer D S δ p

/-- A transfer factor on the matching locus, with the stable and character laws
expressed on its zero extension. -/
structure Factors where
  relative : Bifactor F (N.Pairs E)
  Δ : N.Pairs E → ℂˣ
  ratio : relative.IsFactor Δ
  law : ∀ (δ ε : Regular φ) (c : rationalPoints E.C.toGrp),
    geometricConjugate φ (E.includeCenter c * δ.val) ε.val →
    ∀ (g : rationalPoints G) (p : rationalPoints G),
      N.extend E Δ ε ((rationalTwist α).conj g p) =
        ((S.χ c)⁻¹ : ℂˣ).val * (D.ω g : ℂ) * N.extend E Δ δ p

/-- The component index on rational points. -/
def Source.index (p : Regular α) : ℕ :=
  componentIndex (neutralPoints (D.model p).i) ((rationalTwist α).centralizer p.val)

/-- The normalized orbital integral with the full stabilizer. -/
def Source.fullIntegral (p : Regular α) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  sqrtDiscriminant α p.val * orbital (rationalTwist α) p.val le_rfl (D.full p) D.ω f

namespace Factors
variable {N D S} (A : Factors N D S)

/-- Coefficients use the neutral centralizer convention for the source tests. -/
def coeff (δ : Regular φ) (R : N.Representatives E δ) : Regular α →₀ ℂ :=
  ∑ p ∈ R.reps, Finsupp.single p
    (N.twistRoot * N.extend E A.Δ δ p.val * (D.index p : ℂ)⁻¹)

/-- The simultaneous transfer interface for one auxiliary datum. -/
def matching (h : D.Converges) (k : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val) :
    Matching (D.tests h) (S.tests k) where
  regular := N.rows E
  coeff δ := A.coeff δ.val (R δ)

end Factors

/-- Finiteness of the rational classes contributing to a row. -/
def MatchingFiniteStatement : Prop :=
  NormClassStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J),
    FiniteGeometricOuterOrder α → ∀ (N : NormData α θ) (E : Auxiliary θ φ) (δ : N.rows E),
      Nonempty (N.Representatives E δ.val)

/-- Evaluation of the row in both centralizer conventions, and triviality of
ω on every full matching centralizer. -/
def MatchingSumStatement : Prop :=
  OrbitalCharacterStatement.{u,u} → CentralizerIndexStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (A : Factors N D S), N.CompatibleMeasures D S →
    ∀ (h : D.Converges) (k : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (δ : N.rows E) (f : SchwartzBruhat (rationalPoints G)),
      (∀ p ∈ N.locus E δ.val, (rationalTwist α).centralizer p ≤ D.ω.ker) ∧
      (A.matching h k R).row δ f = N.twistRoot * Weighted.transferredRegularSum
        (rationalTwist α) (fun r : ↥(R δ).reps => r.val.val)
        (fun r => neutralPoints (D.model r.val).i) (fun r => N.extend E A.Δ δ.val r.val.val)
        (fun r => D.normalized h r.val f) ∧
      (A.matching h k R).row δ f = N.twistRoot *
        ∑ p ∈ (R δ).reps, N.extend E A.Δ δ.val p.val * D.fullIntegral p f

/-- Independence of transversals and the central character law for matching rows. -/
def MatchingCovarianceStatement : Prop :=
  OrbitalCharacterStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (A : Factors N D S), N.CompatibleMeasures D S →
    ∀ (h : D.Converges) (k : S.Converges) (R T : ∀ δ : N.rows E, N.Representatives E δ.val)
      (δ ε : N.rows E) (c : rationalPoints E.C.toGrp),
      geometricConjugate φ (E.includeCenter c * δ.val.val) ε.val.val →
      (A.matching h k T).row ε = ((S.χ c)⁻¹ : ℂˣ).val • (A.matching h k R).row δ

end Langlands.Endoscopy.SimultaneousTransfer
