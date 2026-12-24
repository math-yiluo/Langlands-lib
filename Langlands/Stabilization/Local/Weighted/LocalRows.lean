import Langlands.Stabilization.Local.Weighted.FullLeviComparison
import Langlands.Stabilization.Local.Weighted.SourceStability
import Langlands.Stabilization.Local.Weighted.SystemB
import Langlands.Stabilization.Local.Weighted.Induction
import Langlands.Endoscopy.MW.PinnedParameters
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Local triplets, centralizer systems and the invariant row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis Weil.Local.SepClosed
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The pinned MW triplet in the chart at the chosen rational point, with
its character in the coordinates of the orbital integrals. -/
structure LocalTriplet (X : SourceSpace F) where
  pinning : GaloisPinningData F (AlgebraicClosure F) X.G
  triplet : MW.NonarchTriplet pinning
  twist : triplet.θ = X.α
  law : MW.TorusLaw (localProjection F (AlgebraicClosure F))
  chars : MW.CharacterFamily (localProjection F (AlgebraicClosure F))
  extendsLaw : MW.ExtendsLaw _ law chars
  ω : MW.WeilClass pinning (localProjection F (AlgebraicClosure F)) →*
    (rationalPoints X.G →* ℂˣ)
  realizes : MW.RealizesCharacters triplet.reductive pinning _ chars ω
  agrees : ω triplet.a = X.D.ω
  der : GroupScheme (Spec (CommRingCat.of F))
  incl : der ⟶ X.G
  derived : IsDerivedSubgroup incl

variable {X M : SourceSpace F}

/-- Over a characteristic zero field, the dimension used for the simply
connected cover is that of the Lie algebra of the derived subgroup. -/
def LocalTriplet.dimSC (t : LocalTriplet X) : ℕ :=
  letI := t.derived.1.isAffineHom
  Lie.dimension t.der

/-- The quasi-split inner case of the induction, with trivial Weil class. -/
def LocalTriplet.Inner (t : LocalTriplet X) : Prop :=
  IsQuasiSplit X.G ∧ GeometricallyInner X.α ∧ t.triplet.a = 1

open Classical in
def LocalTriplet.kind (t : LocalTriplet X) : TripletKind :=
  if t.Inner then .quasiSplitInner else .other

/-- Geometric images of the rational semisimple points, before conjugacy. -/
def semisimpleImages (X : SourceSpace F) : Set (rationalPoints (geometricGroup X.G)) :=
  baseChangeBasePoint (toAlgebraicClosure F) X.G '' {s | TwistedSemisimple X.α s}

/-- Coordinates for a system of functions of II.1.9. The centralizers
are the neutral subgroups at the geometric images. -/
structure LocalSystemB (X : SourceSpace F) where
  E : semisimpleImages X → Type
  [norm : ∀ s, NormedAddCommGroup (E s)]
  [inner : ∀ s, InnerProductSpace ℝ (E s)]
  P : CentralizerRootData (rationalTwist (geometricTwist X.α)) (semisimpleImages X)
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (AlgebraicClosure F) E
  model : ∀ s : semisimpleImages X, SemisimpleModel (geometricTwist X.α) s.val
  neutral : ∀ s, P.C s = neutralPoints (model s).i
  action : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
    MulAut (rationalPoints (geometricGroup X.G))
  natural : ∀ σ x, (baseChangeBasePointsEquiv (toAlgebraicClosure F) X.G (action σ x)).left =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (baseChangeBasePointsEquiv (toAlgebraicClosure F) X.G x).left
  value : ∀ s, E s → ℚ
  system : IsSystemB P action value

/-- A proper intermediate Levi together with the two inclusions of twisted
spaces. Both the group and space maps must compose to the prescribed maps. -/
structure Intermediate (L : SourceLevi X M) where
  Y : SourceSpace F
  upper : SourceLevi X Y
  lower : SourceLevi Y M
  proper : ¬ IsIso (upper.L.levi ≫ upper.L.incl)
  group : ∀ m, upper.L.chart.i (lower.L.chart.i m) = L.L.chart.i m
  space : ∀ m, upper.L.chart.j (lower.L.chart.j m) = L.L.chart.j m

/-- The inputs of the compact recursion for a fixed choice of weights.
The lower rows act on almost compact classes. -/
structure InvariantInputs (L : SourceLevi X M) where
  Λ : Type
  [finite : Fintype Λ]
  levis : Λ → Intermediate L
  complete : ∀ Y : Intermediate L, ∃! l,
    Set.range (levis l).upper.L.chart.j = Set.range Y.upper.L.chart.j
  J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints X.G)
  φ : ∀ l, X.tests.Test →ₗ[ℂ] (sourceChart (levis l).Y).almost.Q
  lower : ∀ l, sourceGeom M →ₗ[ℂ] Dist (sourceChart (levis l).Y).almost
  components : ∀ l T, FiniteComponents (sourceChart (levis l).Y) (lower l T)
  descends : ∀ T, (sourceChart X).compact.kernel ≤ LinearMap.ker
    (weightedDifference (L := fun l => (sourceChart (levis l).Y).almost) J φ lower T)

attribute [instance] InvariantInputs.finite

variable {L : SourceLevi X M}

/-- MW II.1.6 on geometric inputs and the invariant test quotient. -/
def InvariantInputs.row (I : InvariantInputs L) : sourceGeom M →ₗ[ℂ] Dist X.tests :=
  equivariantWeighted (sourceChart X) (L := fun l => (sourceChart (I.levis l).Y).almost)
    I.J I.φ I.lower I.descends

/-- A linear extension for use with the sums on ambient dual spaces.
Its values off the geometric subspace have no role in the comparison. -/
def InvariantInputs.integral (I : InvariantInputs L) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  I.row.exists_extend.choose

end Langlands.Stabilization.Local.Weighted
