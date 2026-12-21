import Langlands.Endoscopy.Transfer.Archimedean

/-! # Matching on real and complex points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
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

/-- Local-field absolute value, with the squared modulus on complex points. -/
def absF (a : F) : ℝ := ‖a‖ ^ Module.finrank ℝ F

/-- The source discriminant with the moving torus removed, as in Shelstad §5. -/
def sourceRoot (p : Regular α) : ℝ :=
  Real.sqrt (absF (movingDet (adjointDifferential α p.val)) / absF N.det)

/-- Discriminant on the auxiliary group itself. -/
def targetRoot (δ : Regular φ) : ℝ := Real.sqrt (absF (movingDet (adjointDifferential φ δ.val)))

/-- Shelstad's measure convention in local coordinates. The product with the
central kernel lifts the norm on the stabilizer, using the diagram of the pair. -/
def LocalTransfer (dc : Measure (rationalPoints E.C.toGrp)) (δ : Regular φ) (p : Regular α) : Prop :=
  let b := toAlgebraicClosure F
  let C := N.chart
  ∃ t x y, (rationalTwist ((GroupScheme.baseChange b).mapIso α)).conj x (C.sourceT t * C.e) =
      baseChangeBasePoint b G p.val ∧
    (rationalTwist ((GroupScheme.baseChange b).mapIso θ)).conj y (C.targetT (C.ξPoints t) * C.e') =
      baseChangeBasePoint b H (E.project δ.val) ∧
    ∃ e : OpenPartialHomeomorph (rationalPoints E.C.toGrp × (rationalTwist α).centralizer p.val)
        ((rationalTwist φ).centralizer δ.val),
      (1, 1) ∈ e.source ∧ e (1, 1) = 1 ∧
      (∀ z ∈ e.source, (1, z.2) ∈ e.source ∧
        (e z).val = E.includeCenter z.1 * (e (1, z.2)).val ∧
        ∃ s, x * baseChangeBasePoint b G z.2.val * x⁻¹ = C.sourceT s ∧
          y * baseChangeBasePoint b H (E.project (e z).val) * y⁻¹ = C.targetT (C.ξPoints s)) ∧
      MeasurePreserving e
        (ENNReal.ofReal (absF N.det)⁻¹ • (dc.prod (D.orbit p).dh).restrict e.source)
        ((S.orbit δ).dh.restrict e.target)

/-- One central measure for all matching pairs, and transport within rational orbits. -/
structure CompatibleMeasures : Prop where
  source : ∀ p q : Regular α, ∀ x, (rationalTwist α).conj x p.val = q.val → D.Transport p q x
  target : S.Coherent
  transfer : ∃ dc : Measure (rationalPoints E.C.toGrp), dc.IsHaarMeasure ∧
    ∀ δ (p : Regular α), p.val ∈ N.locus E δ → LocalTransfer N D S dc δ p

/-- Both transformation laws on the extension of a non-discriminant factor by zero. -/
def FactorLaw (b : N.Pairs E → ℂˣ) : Prop :=
  ∀ (δ ε : Regular φ) (c : rationalPoints E.C.toGrp),
    geometricConjugate φ (E.includeCenter c * δ.val) ε.val →
    ∀ (x : rationalPoints G) (p : rationalPoints G),
      N.extend E b ε ((rationalTwist α).conj x p) =
        ((S.χ c)⁻¹ : ℂˣ).val * (D.ω x : ℂ) * N.extend E b δ p

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]

/-- Coefficient of the unnormalized full-stabilizer orbital integral. -/
def rawFactor (b : N.Pairs E → ℂˣ) (δ : Regular φ) (p : Regular α) : ℂ :=
  N.extend E b δ p.val * (sourceRoot N p / (targetRoot δ : ℂ))

/-- Sum with one term for each rational orbit in the matching locus. -/
def transferSum (b : N.Pairs E → ℂˣ) (δ : Regular φ) (R : N.Representatives E δ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : ℂ :=
  ∑ p ∈ R.reps, rawFactor N b δ p * sourceOrbital D p f

/-- Matching on every strongly ambient-regular row, including those without rational norms. -/
def Matches (b : N.Pairs E → ℂˣ) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (g : auxiliaryTests S W) : Prop :=
  CompatibleMeasures N D S ∧ ∀ δ : N.rows E,
    Nonempty (N.Representatives E δ.val) ∧ Nonempty (StableRepresentatives φ δ.val) ∧
    ∀ (R : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val),
      stableOrbitalIntegral S δ.val T g = transferSum N D b δ.val R f

end Definitions

/-- Finiteness, independence of representatives, and conversion to normalized integrals. -/
def MatchingStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : SourceData α)
    (E : Auxiliary θ φ) (S : StableData E),
    Nonempty (∀ δ : N.rows E, N.Representatives E δ.val) ∧
    Nonempty (∀ δ : Regular φ, StableRepresentatives φ δ) ∧
    (∀ p : Regular α, 0 < sourceRoot N p) ∧ (∀ δ : Regular φ, 0 < targetRoot δ) ∧
    ∀ b : N.Pairs E → ℂˣ, FactorLaw N D S b → CompatibleMeasures N D S →
    ∀ (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : auxiliaryTests S W),
      (∀ (δ : N.rows E) (R R' : N.Representatives E δ.val) (T T' : StableRepresentatives φ δ.val),
        transferSum N D b δ.val R f = transferSum N D b δ.val R' f ∧
        stableOrbitalIntegral S δ.val T g = stableOrbitalIntegral S δ.val T' g) ∧
      ∀ (R : ∀ δ : N.rows E, N.Representatives E δ.val)
        (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val),
        Matches N D S b f g ↔ ∀ δ : N.rows E,
          targetRoot δ.val * stableOrbitalIntegral S δ.val (T δ) g =
            ∑ p ∈ (R δ).reps, N.extend E b δ.val p.val * (sourceRoot N p * sourceOrbital D p f)

end Langlands.Endoscopy.Transfer.Archimedean
