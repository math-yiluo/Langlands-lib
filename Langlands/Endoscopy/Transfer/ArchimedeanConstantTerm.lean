import Langlands.Endoscopy.Transfer.ArchimedeanAuxiliaryParabolic

/-! # Levi restriction of matching over the real and complex fields -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u
set_option autoImplicit false
set_option maxHeartbeats 600000

variable (F : Type u) [RCLike F]

/-- The group, twist and Lie group structure used for smooth tests. -/
structure SmoothGroup where
  G : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine G.X.left]
  [affine : IsAffineHom G.X.hom]
  [finite : LocallyOfFiniteType G.X.hom]
  α : G ≅ G
  V : Type u
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [atlas : ChartedSpace V (rationalPoints G)]
  [lie : LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]

attribute [instance] SmoothGroup.aff SmoothGroup.affine SmoothGroup.finite
  SmoothGroup.norm SmoothGroup.space SmoothGroup.dim SmoothGroup.atlas SmoothGroup.lie

/-- The target with its auxiliary group, central character and measures. -/
structure SmoothTarget where
  H : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine H.X.left]
  [affine : IsAffineHom H.X.hom]
  [finite : LocallyOfFiniteType H.X.hom]
  θ : H ≅ H
  J : SmoothGroup F
  E : Auxiliary θ J.α
  S : StableData E

attribute [instance] SmoothTarget.aff SmoothTarget.affine SmoothTarget.finite

variable {F} (X M : SmoothGroup F) (Y Z : SmoothTarget F)

abbrev SmoothGroup.tests := ManifoldTestFunction 𝓘(ℝ, X.V) (rationalPoints X.G)
abbrev SmoothTarget.tests := ↥(auxiliaryTests Y.S Y.J.V)

/-- Matching data including measure compatibility and the two factor transformation laws. -/
structure Problem where
  N : NormData X.α Y.θ
  D : SourceData X.α
  b : N.Pairs Y.E → ℂˣ
  law : FactorLaw N D Y.S b
  measures : CompatibleMeasures N D Y.S

variable {X M Y Z}

abbrev Problem.matches (A : Problem X Y) (f : X.tests) (g : Y.tests) :=
  Matches A.N A.D Y.S A.b f g

/-- Smoothness needed for the two factors of a normalized constant term. -/
def SmoothChart (P : ParabolicChart (rationalTwist X.α) (rationalTwist M.α)) : Prop :=
  ContMDiff 𝓘(ℝ, M.V) 𝓘(ℝ, ℂ) ∞ (fun y => (P.root y : ℂ)) ∧
  ContMDiff (𝓘(ℝ, M.V).prod (𝓘(ℝ, X.V).prod 𝓘(ℝ, X.V))) 𝓘(ℝ, X.V) ∞
    (fun z : rationalPoints M.G × rationalPoints X.G × rationalPoints X.G =>
      (rationalTwist X.α).conj z.2.2 ((rationalTwist X.α).right (P.j z.1) z.2.1))

/-- Comparison of rational classes in two loci. The upper locus may be empty. -/
structure ClassComparison (P : ParabolicChart (rationalTwist X.α) (rationalTwist M.α))
    (s : Set (rationalPoints M.G)) (t : Set (rationalPoints X.G))
    (checkOrbit : Regular X.α → Regular M.α → Prop) : Prop where
  lift : ∀ p : Regular M.α, p.val ∈ s →
    ∃ q : Regular X.α, P.j p.val = q.val ∧ q.val ∈ t ∧ checkOrbit q p
  covers : ∀ q ∈ t, ∃ p ∈ s, (rationalTwist X.α).IsConjugate ⊤ (P.j p) q
  reflects : ∀ p ∈ s, ∀ r ∈ s, (rationalTwist X.α).IsConjugate ⊤ (P.j p) (P.j r) →
    (rationalTwist M.α).IsConjugate ⊤ p r

variable (A : Problem X Y) (B : Problem M Z)

/-- A pair of parabolic charts for the two sides of transfer. -/
structure Restriction where
  P : ParabolicChart (rationalTwist X.α) (rationalTwist M.α)
  Q : AuxiliaryParabolic Y.E Z.E
  smoothP : SmoothChart P
  smoothQ : SmoothChart Q.chart
  source : P.Iwasawa A.D.dg B.D.dg
  target : Q.chart.Iwasawa Y.S.dg Z.S.dg
  radical : P.U ≤ A.D.ω.ker
  character : B.D.ω = A.D.ω.comp P.i.toMonoidHom
  central : Z.S.χ = Y.S.χ.comp (rationalPoints.map (CommGroupScheme.groupHom Q.center.hom))

namespace Restriction
variable {A B} (L : Restriction A B)

/-- The two pairs are related by both inclusions. -/
def extendsPair (p : B.N.Pairs Z.E) (q : A.N.Pairs Y.E) : Prop :=
  L.Q.chart.j p.val.1.val = q.val.1.val ∧ L.P.j p.val.2 = q.val.2

/-- Common rows are lower matching rows that lift to ambient matching rows. -/
def common : Set (B.N.rows Z.E) :=
  {p | ∃ q : A.N.rows Y.E, L.Q.chart.j p.val.val = q.val.val}

/-- Rational orbit descent, the measure and Jacobian comparisons, and comparison
of the relative factors with one common absolute normalization if possible. -/
structure Compatible : Prop where
  classes : ∀ (p : B.N.rows Z.E) (q : A.N.rows Y.E), L.Q.chart.j p.val.val = q.val.val →
    ClassComparison L.P (B.N.locus Z.E p.val) (A.N.locus Y.E q.val)
      (fun y x => OrbitComparison L.P A.D.toMeasures B.D.toMeasures y x
        (sourceRoot A.N y) (sourceRoot B.N x)) ∧
    ClassComparison L.Q.chart {x | geometricConjugate Z.J.α p.val.val x}
      {y | geometricConjugate Y.J.α q.val.val y}
      (fun y x => OrbitComparison L.Q.chart Y.S.toMeasures Z.S.toMeasures y x
        (targetRoot q.val) (targetRoot p.val))
  relative : ∀ p q, L.extendsPair p q → ∀ r s, L.extendsPair r s →
    B.b p / B.b r = A.b q / A.b s
  normalization : (∃ p q, L.extendsPair p q) →
    ∃ p q, L.extendsPair p q ∧ B.b p = A.b q

/-- The prescribed source and auxiliary constant terms, pointwise. -/
def terms (f : X.tests) (g : Y.tests) (h : M.tests) (k : Z.tests) : Prop :=
  h.val = L.P.constant A.D.ω f.val ∧ k.val = L.Q.chart.constant 1 g.val

end Restriction

/-- Continuity of the unnormalized stable orbital integrals on the lower rows. -/
def Problem.StableContinuous : Prop :=
  ∀ (k : Z.tests) (T : ∀ p : B.N.rows Z.E, StableRepresentatives Z.J.α p.val),
    Continuous fun p => stableOrbitalIntegral Z.S p.val (T p) k

/-- Continuity of the matching sums for a single lower source test. -/
def Problem.RowContinuous (h : M.tests) : Prop :=
  ∀ R : ∀ p : B.N.rows Z.E, B.N.Representatives Z.E p.val,
    Continuous fun p => transferSum B.N B.D B.b p.val (R p) h

/-- Descent on common rows, a criterion for extension, and the weighted
formula for a finite family of embeddings with the same target. -/
def ConstantTermStatement : Prop :=
  OrbitalStatement.{u} → MatchingStatement.{u} → ParabolicStatement.{u} →
  AuxiliaryParabolicStatement.{u} →
  ∀ {F : Type u} [RCLike F] (X : SmoothGroup F) (Y Z : SmoothTarget F) (A : Problem X Y),
    (∀ (M : SmoothGroup F) (B : Problem M Z) (L : Restriction A B),
      (∃ c : X.tests →ₗ[ℂ] M.tests, ∃ d : Y.tests →ₗ[ℂ] Z.tests,
        ∀ f g, L.terms f g (c f) (d g)) ∧
      (L.Compatible → ∀ f g h k, A.matches f g → L.terms f g h k →
        (∀ p ∈ L.common, ∀ (R : B.N.Representatives Z.E p.val)
          (T : StableRepresentatives Z.J.α p.val),
          stableOrbitalIntegral Z.S p.val T k = transferSum B.N B.D B.b p.val R h) ∧
        (Dense L.common → B.StableContinuous →
          (B.matches h k ↔ B.RowContinuous h) ∧
          (B.matches h k ↔ ∃ k' : Z.tests, B.matches h k')))) ∧
    ∀ (I : Type u) (s : Finset I) (w : I → ℂ) (M : I → SmoothGroup F)
      (B : ∀ i, Problem (M i) Z) (L : ∀ i, Restriction A (B i))
      (f : X.tests) (g : Y.tests) (h : ∀ i, (M i).tests) (k : I → Z.tests),
      A.matches f g → (∀ i ∈ s, (L i).Compatible ∧ (L i).terms f g (h i) (k i)) →
      ∀ (p : Regular Z.J.α) (T : StableRepresentatives Z.J.α p)
        (R : ∀ i ∈ s, (B i).N.Representatives Z.E p),
        (∀ i ∈ s, ∃ hp : p ∈ (B i).N.rows Z.E, (⟨p, hp⟩ : (B i).N.rows Z.E) ∈ (L i).common ∨
          (Dense (L i).common ∧ (B i).StableContinuous ∧ (B i).RowContinuous (h i))) →
        stableOrbitalIntegral Z.S p T (∑ i ∈ s, w i • k i) =
          ∑ i ∈ s.attach, w i.val * transferSum (B i.val).N (B i.val).D (B i.val).b p
            (R i.val i.property) (h i.val)

end Langlands.Endoscopy.Transfer.Archimedean
