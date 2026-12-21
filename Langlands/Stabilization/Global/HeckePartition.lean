import Langlands.Stabilization.Global.HeckeDiscrete
import Langlands.TraceFormula.TwistedDiscrete.SelectionFixedVectors

/-! # The partition of the discrete spectrum before parametrization -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe r
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

namespace HeckeJoint
variable {S : Finset (FinitePlace F)} (J : HeckeJoint X S)

/-- Existence of infinitesimal and spherical characters on irreducibles
admitting nonzero outside fixed vectors. -/
def Characters (hG : IsConnectedReductive X.G) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F X.G J.twist.smooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F X.G J.twist.smooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F J.twist.dim)
    (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F X.G) := LieGroup.of_le (n := ∞) (by simp)
  let ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} hG
  let U := CanonicalSelectedTrace.outside (G := X.G) X.U.K S
  ∀ V, IsIrreducibleSubrepresentation ρ V →
    fixedIn ρ V (U : Set (AdelicGroupPoints F X.G)) ≠ ⊥ →
    ∃ (ν : CanonicalInfinitesimalCharacter F X.G J.twist.smooth)
      (χ : LevelHeckeAlgebra ℂ J.K.subgroup →ₐ[ℂ] ℂ),
      IsSelectedByInvariants 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F J.twist.dim)
        ρ (norm_canonicalL2RightAction hG) (ofInfinite F X.G).toMonoidHom ν U
        (awayPoints F X.G S) (awayHeckeValue (awayPoints F X.G S) J.K χ) V

/-- Retain all occurring pairs, independently of the choice of test. -/
def Full (hG : IsConnectedReductive X.G) : Prop :=
  ∀ a, (levelSelectedParts hG J.twist.smooth a.1 X.U.K S
    (awayHeckeValue (awayPoints F X.G S) J.K a.2)).Nonempty → a ∈ J.pairs

end HeckeJoint

namespace HeckeDiscrete
variable (D : HeckeDiscrete X)

/-- The archimedean model and norm do not vary with the excluded finite places. -/
def CommonNorms : Prop :=
  ∀ S h T k,
    (⟨(D.level S h).twist, (D.level S h).norms⟩ :
      Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ) =
    ⟨(D.level T k).twist, (D.level T k).norms⟩

abbrev Parts := isotypicParts (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0}
  D.reductive) (norm_canonicalL2RightAction D.reductive)

/-- A nonzero vector of the isotypic part fixed by the outside level. -/
def Visible (S : Finset (FinitePlace F)) (E : D.Parts) : Prop :=
  fixedIn (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive)
    E.val (CanonicalSelectedTrace.outside (G := X.G) X.U.K S : Set (AdelicGroupPoints F X.G)) ≠ ⊥

/-- The partition at a single level and the restriction law for the labels. -/
structure Selections : Prop where
  visible : ∀ E : D.Parts, ∃ S, X.V ⊆ S ∧ D.Visible S E
  selected : ∀ S h (E : D.Parts), D.Visible S E ↔
    ∃! a, E ∈ (D.level S h).ordinaryParts D.reductive a
  compatible : ∀ S h T k (i : S ⊆ T) (E : D.Parts) (a : (D.level S h).pairs)
    (b : (D.level T k).pairs), E ∈ (D.level S h).ordinaryParts D.reductive a →
    E ∈ (D.level T k).ordinaryParts D.reductive b →
    (D.level S h).radius a = (D.level T k).radius b ∧
    restrict i ((D.level S h).family a) = (D.level T k).family b

/-- Every isotypic part occurs at exactly one radius and one image class. -/
structure Partition {Q : Type r} (q : ↥(X.U.CA X.D) → Q) : Prop where
  cover : ∀ t c, D.Covers q t c
  exhaustive : ∀ E : D.Parts, ∃ t c, E ∈ D.parts q t c
  nonneg : ∀ t c, (D.parts q t c).Nonempty → 0 ≤ t
  disjoint : ∀ t c t' c', (t, c) ≠ (t', c') → Disjoint (D.parts q t c) (D.parts q t' c')

end HeckeDiscrete

/-- Before any use of a parameter classification, group the actual ordinary
isotypic parts by the imaginary radius and a map of global Hecke classes. -/
def HeckePartitionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X), D.CommonNorms →
    (∀ S h, (D.level S h).Characters D.reductive) →
    (∀ S h, (D.level S h).Full D.reductive) →
    D.Selections ∧ ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q), D.Partition q

end Langlands.Stabilization.Global
