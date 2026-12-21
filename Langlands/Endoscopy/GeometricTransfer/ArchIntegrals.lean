import Langlands.Endoscopy.GeometricTransfer.ArchTest
import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex

/-! # Normalized orbital forms on real and complex points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section Weighted
variable {A : Type u} [Group A] (B : TwistedSpace A A) (z : A) (w : A →* ℂˣ)

/-- Restriction with the character, on any linear test subspace. -/
def restriction (U : Submodule ℂ (A → ℂ)) : U →ₗ[ℂ] (LeftQuotient (B.centralizer z) → ℂ) where
  toFun f := weightedOrbit B z le_rfl w f.val
  map_add' f g := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a => exact mul_add (w a : ℂ) (f.val (B.conj a z)) (g.val (B.conj a z))
    · exact (zero_add _).symm
  map_smul' c f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a => exact mul_left_comm (w a : ℂ) c (f.val (B.conj a z))
    · exact (smul_zero _).symm

theorem orbital_zero [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] {dg : Measure A}
    (m : OrbitMeasure dg (B.centralizer z)) (f : A → ℂ) (h : ∀ x, f (B.conj x z) = 0) :
    orbital B z le_rfl m w f = 0 := by
  have hz : weightedOrbit B z le_rfl w f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a => exact (congrArg ((w a : ℂ) * ·) (h a)).trans (mul_zero _)
    · rfl
  rw [orbital, hz]
  exact integral_zero _ _

end Weighted

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- Add the neutral centralizer measures to the full measures of one-datum transfer. -/
structure Neutral (D : SourceData α) where
  model : ∀ p : Regular α, RegularModel α p.val
  le : ∀ p, neutralPoints (model p).i ≤ (rationalTwist α).centralizer p.val
  measure : ∀ p, OrbitMeasure D.dg (neutralPoints (model p).i)
  components : ∀ p, Components (le p) (measure p) (D.orbit p)

section Source
variable (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]

/-- Absolute integrability for the full centralizer orbital integrals. -/
def SourceConverges : Prop := ∀ (p : Regular α)
  (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
  Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val) (D.orbit p).ν

/-- Index on rational points, with cosets of the algebraic identity component. -/
def index (p : Regular α) : ℕ :=
  componentIndex (neutralPoints (M.model p).i) ((rationalTwist α).centralizer p.val)

theorem index_ne_zero (p : Regular α) : (index D M p : ℂ) ≠ 0 := by
  let := (M.components p).finite
  have : Nonempty (LeftQuotient ((neutralPoints (M.model p).i).subgroupOf
      ((rationalTwist α).centralizer p.val))) := ⟨leftQuotientMap _ 1⟩
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [IsAffineHom G.X.hom]

/-- Normalization by the full moving discriminant and the rational component index. -/
def source (h : SourceConverges D V) (p : Regular α) :
    (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)).tests →ₗ[ℂ] ℂ :=
  ((targetRoot p : ℂ) * index D M p) • integrateForms (D.orbit p).ν
    (restriction (rationalTwist α) p.val D.ω (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G)))
    (h p)

theorem source_apply (h : SourceConverges D V) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    source D M V h p f = (targetRoot p : ℂ) * index D M p * sourceOrbital D p f := rfl

theorem inv_index_source (h : SourceConverges D V) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (index D M p : ℂ)⁻¹ * source D M V h p f = (targetRoot p : ℂ) * sourceOrbital D p f := by
  rw [source_apply, mul_assoc (targetRoot p : ℂ), mul_left_comm, inv_mul_cancel_left₀ (index_ne_zero D M p)]

/-- The same form is the integral against the neutral centralizer quotient measure. -/
theorem source_neutral (h : SourceConverges D V) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    source D M V h p f = (targetRoot p : ℂ) *
      orbital (rationalTwist α) p.val (M.le p) (M.measure p) D.ω f.val := by
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have ht : (rationalTwist α).IsTopological := TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv α
      continuous_toFun := continuous_rationalPointMap F α.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F α.inv.hom.hom }
  have hc := centralizerIndex (rationalTwist α) ht p.val _ (M.le p)
    (fun _ hz _ ha => (M.model p).commute hz (M.le p ha))
    D.dg (M.measure p) (D.orbit p) ⟨M.components p⟩
  have he : (index D M p : ℂ)⁻¹ *
      orbital (rationalTwist α) p.val (M.le p) (M.measure p) D.ω f.val = sourceOrbital D p f :=
    (hc.2 D.ω D.continuous f.val f.property.1.continuous).2
  rw [source_apply, ← he, mul_assoc, mul_inv_cancel_left₀ (index_ne_zero D M p)]

theorem source_converges [FiniteDimensional ℝ V] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (ho : OrbitalStatement.{u}) : SourceConverges D V := ho.1 G V α D

end Source

section Stable
variable (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)]

/-- Use the same extension and inverse character as one-datum transfer. -/
abbrev aux := ArchTest.auxiliary 𝓘(ℝ, W) E.project E.includeCenter S.χ

omit [LocallyOfFiniteType H.X.hom] in
theorem aux_eq : (aux S W).tests = auxiliaryTests S W := by
  ext f
  constructor
  · rintro ⟨hf, ⟨K, hK⟩, he⟩
    exact ⟨hf, by simpa using he, K, K.isCompact, fun _ hx => hK (subset_tsupport _ hx)⟩
  · rintro ⟨hf, he, K, hK, hs⟩
    let : T2Space (rationalPoints H) := rationalPoint_t2Space F H
    have hp : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
    exact ⟨hf, ⟨⟨K, hK⟩, closure_minimal (fun x hx => hs x hx) (hK.isClosed.preimage hp)⟩,
      by simpa using he⟩

def toAux (g : (aux S W).tests) : auxiliaryTests S W :=
  ⟨g.val, (aux_eq S W) ▸ g.property⟩

def StableConverges : Prop := ∀ (p : Regular φ) (g : (aux S W).tests),
  Integrable (weightedOrbit (rationalTwist φ) p.val le_rfl 1 g.val) (S.orbit p).ν

variable [IsAffineHom H.X.hom]

/-- The individual integral in upstairs full-centralizer coordinates, with the
square root computed on the projected group. -/
def individual (h : StableConverges S W) (p : Regular φ) : (aux S W).tests →ₗ[ℂ] ℂ :=
  (Real.sqrt (absF (movingDet (adjointDifferential θ (E.project p.val)))) : ℂ) •
    integrateForms (S.orbit p).ν (restriction (rationalTwist φ) p.val 1 (aux S W).tests) (h p)

/-- The stable form sums one term per rational orbit. -/
def stable (h : StableConverges S W) (R : ∀ p : Regular φ, StableRepresentatives φ p)
    (p : Regular φ) : (aux S W).tests →ₗ[ℂ] ℂ :=
  ∑ q ∈ (R p).reps, individual S W h q

/-- Comparison with the raw single-datum sum under equality of discriminants. -/
theorem stable_apply [IsAffineHom J.X.hom] (h : StableConverges S W)
    (R : ∀ p : Regular φ, StableRepresentatives φ p) (p : Regular φ) (g : (aux S W).tests)
    (hd : ∀ q ∈ (R p).reps,
      Real.sqrt (absF (movingDet (adjointDifferential θ (E.project q.val)))) = targetRoot p) :
    stable S W h R p g = (targetRoot p : ℂ) * stableOrbitalIntegral S p (R p) (toAux S W g) := by
  rw [stable, LinearMap.sum_apply, stableOrbitalIntegral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [individual, hd q hq]
  rfl

theorem stable_converges [IsAffineHom J.X.hom] [FiniteDimensional ℝ W]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (ho : OrbitalStatement.{u}) : StableConverges S W :=
  fun p g => (ho.2 H J W θ φ E S).1 p (toAux S W g)

end Stable
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
