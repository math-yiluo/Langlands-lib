import Langlands.Endoscopy.Transfer.ArchimedeanLocalization
import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Mathlib.Algebra.Polynomial.GroupRingAction

/-! # Compact control of the norm correspondence by finite orbit polynomials -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u v w

namespace OrbitPolynomial

section
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ) {P : Type v} {Q : Type w}
  (src : rationalPoints G → P) (tgt : rationalPoints H → Q)

/-- The image of the norm correspondence in target parameters over a source parameter. -/
def fiber (s : P) : Set Q :=
  {r | ∃ x y, src x = s ∧ tgt y = r ∧ N.Related y x}

local notation "K" => AlgebraicClosure F
local notation "b" => toAlgebraicClosure F

/-- Target coordinates are torus functions. Their orbit polynomials have
coefficients that descend continuously to source parameters. The identities
are tested separately on the two sides of the geometric norm chart. -/
structure Coordinates [TopologicalSpace F] [TopologicalSpace P] [TopologicalSpace Q] where
  Index : Type u
  [finite : Finite Index]
  coord : Q → Index → F
  closed : Topology.IsClosedEmbedding coord
  A : Type u
  [ringA : CommRing A]
  Weyl : Type u
  [group : Group Weyl]
  [fintype : Fintype Weyl]
  [action : MulSemiringAction Weyl A]
  fn : Index → A
  ev : rationalPoints N.chart.Q.torus.toGrp → A →+* K
  poly : Index → P → Polynomial F
  continuous : ∀ i n, Continuous (fun s => (poly i s).coeff n)
  source : ∀ i p t x,
    (rationalTwist ((GroupScheme.baseChange b).mapIso α)).conj x
      (N.chart.sourceT t * N.chart.e) = baseChangeBasePoint b G p →
    (poly i (src p)).map (algebraMap F K) =
      (prodXSubSMul Weyl A (fn i)).map (ev (N.chart.ξPoints t))
  target : ∀ i δ t y,
    (rationalTwist ((GroupScheme.baseChange b).mapIso θ)).conj y
      (N.chart.targetT t * N.chart.e') = baseChangeBasePoint b H δ →
    algebraMap F K (coord (tgt δ) i) = ev t (fn i)

attribute [instance] Coordinates.finite Coordinates.ringA Coordinates.group
  Coordinates.fintype Coordinates.action

end

/-- The compactness assertion concerns only the norm correspondence.
It gives a local criterion for nonarchimedean transfer without a proper
map of ambient parameter spaces and the compactness needed for smooth
localization at archimedean places. -/
def SupportStatement : Prop :=
  (∀ {F : Type u} [NormedField F] [ProperSpace F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ)
    {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
    (src : rationalPoints G → P) (tgt : rationalPoints H → Q),
    Coordinates N src tgt →
    (∀ s, (fiber N src tgt s).Finite) ∧
    ∀ K : Set P, IsCompact K → ∃ L : Set Q, IsCompact L ∧ ∀ s ∈ K, fiber N src tgt s ⊆ L) ∧
  (MatchingStatement.{u} →
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F) (Y : StableSpace F)
      (A : LocalMatching X Y) {P : Type v} {Q : Type w}
      [TopologicalSpace P] [TopologicalSpace Q] [ZeroDimensionalSpace Q]
      (s : OrbitParameter X.α P) (t : StableParameter Y.E Q),
      Coordinates A.N s.value t.value →
      ∀ f : X.tests.Test, (∃ g : Y.tests.Test, Matches A.A f g) ↔
        ∀ r : Q, ∃ g : Y.tests.Test,
          ∀ᶠ δ in comap (fun δ : A.N.rows Y.E => t.value (Y.E.project δ.val.val)) (𝓝 r),
            Y.tests.orbital δ.val g = A.rows.row δ f) ∧
  ∀ {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
    {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
    {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (C : GeometricTransfer.ArchIntegrals.Parameters N E V W P Q),
    Coordinates N C.src C.tgt → Archimedean.Localization.CompactOver C

end OrbitPolynomial
end Langlands.Endoscopy.Transfer
