import Langlands.Endoscopy.Archimedean.CompactTransfer
import Langlands.Endoscopy.GeometricTransfer.KImage

/-! # Compact type bounds on real orbital quotients with Haar lines -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open GeometricTransfer SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

/-- A choice of maximal compact subgroup on real points. -/
structure Choice (G : GroupScheme (Spec (CommRingCat.of ℝ)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] where
  K : Subgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  maximal : ∀ H : Subgroup (rationalPoints G), K ≤ H → IsCompact (H : Set (rationalPoints G)) → H = K

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

private theorem twist_topological [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) :
    (rationalTwist θ).IsTopological :=
  TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv θ
      continuous_toFun := continuous_rationalPointMap ℝ θ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap ℝ θ.inv.hom.hom }

/-- Smooth compactly supported tests on a component in rational coordinates. -/
def component (c : KOrbital.Component α) (k : @Choice G c.affine c.finiteType) : Tests.{0,0} := by
  let := c.affine
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  exact {
    G := rationalPoints G
    X := rationalPoints G
    hausdorff := rationalPoint_t2Space ℝ G
    twist := rationalTwist α
    topological := twist_topological α
    K := k.K
    compact := k.compact
    maximal := k.maximal
    test := (ArchTest.source 𝓘(ℝ, c.V) (rationalPoints G)).tests
    continuous := fun _ h => h.1.continuous }

/-- Auxiliary smooth tests, compactly supported downstairs, modulo the common
kernel of the normalized stable orbital integrals. -/
def target (Y : RealStable) (k : Choice Y.J) : Target.{0,0} where
  G := rationalPoints Y.J
  X := rationalPoints Y.J
  hausdorff := rationalPoint_t2Space ℝ Y.J
  twist := rationalTwist Y.φ
  topological := twist_topological Y.φ
  K := k.K
  compact := k.compact
  maximal := k.maximal
  test := (ArchIntegrals.aux Y.S Y.W).tests
  continuous := fun _ h => h.1.continuous
  ker := Y.orbital.tests.kernel

variable {K : MW.KSpace} (C : KOrbital.Data K)

abbrev Compacts := ∀ i, @Choice (K.family.component i).G (C i).affine (C i).finiteType
abbrev tests (k : Compacts C) := fun i => component (C i) (k i)

variable {C} (Z : KDiagram C)

abbrev AuxiliaryCompacts := ∀ z, Choice (Z.upper z).J
abbrev targets (l : AuxiliaryCompacts Z) := fun z => target (Z.upper z) (l z)

variable (k : Compacts C) (l : AuxiliaryCompacts Z)
  (L : ∀ z, KOrbital.I C →L[ℂ] (Z.upper z).SI)

/-- The source test map to the invariant quotient with the common Haar line. -/
def projectTest (C : KOrbital.Data K) (k : Compacts C) :
    Source (tests C k) →ₗ[ℂ] KDiagram.MeasuredSource C :=
  (KOrbital.testCoord C (KOrbital.I C)).symm.toLinearMap.comp (KOrbital.invariant C).proj.toLinearMap

/-- The family on raw source tests in fixed target Haar coordinates. -/
def transfers (z : Z.E) : Source (tests C k) →ₗ[ℂ] (targets Z l z).Stable :=
  (L z).toLinearMap.comp (KOrbital.invariant C).proj.toLinearMap

/-- Compact bounds on the measured invariant class are imposed on a representative. -/
def SourceBound {C : KOrbital.Data K} (k : Compacts C) (Ω : Finset (Types (tests C k)))
    (x : KDiagram.MeasuredSource C) : Prop :=
  ∃ f, HasTypes (tests C k) Ω f ∧ projectTest C k f = x

/-- Componentwise compact bounds on the measured stable classes upstairs. -/
def TargetBound (Ω' : ∀ z, Finset (targets Z l z).Types) (y : Z.MeasuredElliptic) : Prop :=
  ∀ z, (targets Z l z).Image (Ω' z) ((Z.upper z).measuredCoord (y z))

/-- Forward compact bounds and a uniform converse, on both the full and
cuspidal images in the real diagram. -/
def BoundedImage : Prop :=
  (∀ Ω, ∃ Ω', ∀ x, SourceBound (C := C) k Ω x → TargetBound Z l Ω' (Z.measuredTests L x)) ∧
  (∀ Ω', ∃ Ω, ∀ y, TargetBound Z l Ω' y →
    ((∃! w, Z.Extends w y) ↔ ∃! x, SourceBound k Ω x ∧ Z.measuredTests L x = y) ∧
    (y ∈ Z.measuredCuspidalTarget ↔ ∃! x, x ∈ Z.measuredCuspidal ∧ SourceBound k Ω x ∧
      Z.measuredTests L x = y))

/-- Under the simultaneous image theorem, compact control on raw tests is
equivalent to the bounded image statements on the measured quotients. -/
def KSpaceCompactImageStatement : Prop :=
  ∀ {K : MW.KSpace} (C : KOrbital.Data K) (Z : KDiagram C) (k : Compacts C)
    (l : AuxiliaryCompacts Z) (L : ∀ z, KOrbital.I C →L[ℂ] (Z.upper z).SI),
    Z.MeasuredImage L →
    (Control (tests C k) (targets Z l) (transfers Z k l L) ↔ BoundedImage Z k l L)

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
