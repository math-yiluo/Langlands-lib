import Langlands.Stabilization.Descent.UnitaryChart
import Langlands.Stabilization.Descent.DescentComponents
import Langlands.Stabilization.Descent.DescentSelection
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # The orthogonal centralizer and the rational fibre at the unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.TwistedConjugacy
open TwistedElliptic TwistedElliptic.Centralizer

namespace UnitaryOrbit

/-- Rational matrices in the geometric coordinates. -/
def overQ (X : Mat) : Prop := ∀ i j, ∃ r : ℚ, X i j = (r : K)

/-- The special orthogonal equations in the row convention. -/
def specialOrthogonal (B X : Mat) : Prop := X.det = 1 ∧ X * B * Xᵀ = B

namespace Chart

variable (C : Chart)

abbrev Z := TwistedElliptic.Centralizer.full C.hG C.θ 1
abbrev I := stable C.hG C.θ 1

/-- The inclusion of the stable centralizer of the rational identity. -/
abbrev Inclusion := DescentInclusion (Gal ℚ) (Geom C.I) (Geom C.G)

/-- Conjugacy to the starting point by a rational element, after the change
of base point of VII.8.4. -/
def returns (y : Geom C.G) : Prop :=
  ∃ r : rationalPoints C.G, endpoint C.θ 1 y = geometricPoint ((rationalTwist C.θ).conj r 1)

end Chart
end UnitaryOrbit

open UnitaryOrbit

/-- Identify the full centralizer with the connected special orthogonal group
and compute the three indices of the stable centralizer. -/
def UnitaryCentralizerStatement : Prop :=
  ∀ C : Chart,
    ConnectedSpace C.Z.group.X.left ∧
    geomStable C.hG C.θ 1 = geomFull C.hG C.θ 1 ∧
    (GaloisH1.onPoints (identityComponentι C.Z.group ≫ C.Z.hom)).range = geomFull C.hG C.θ 1 ∧
    C.ρ '' (geomFull C.hG C.θ 1 : Set (Geom C.G)) = {X | specialOrthogonal P X} ∧
    (∀ t ∈ geomFull C.hG C.θ 1, ∀ σ : Gal ℚ, C.ρ (σ • t) = (C.ρ t).map σ) ∧
    (∀ x, C.m x = g C.a → ∀ t,
      t ∈ C.L.connectedPoints (C.q x) ↔ specialOrthogonal S (C.m t)) ∧
    (∃ t u, t ∈ geomFull C.hG C.θ 1 ∧ u ∈ geomFull C.hG C.θ 1 ∧ ¬ Commute t u) ∧
    let ZF := (rationalTwist C.θ).centralizer 1
    let IF := stablePoints C.hG C.θ 1
    let HF := neutralPoints C.Z.hom
    (C.ρ ∘ geometricPoint) '' (ZF : Set (rationalPoints C.G)) =
      {X | overQ X ∧ specialOrthogonal P X} ∧
    IF = ZF ∧ HF = ZF ∧ (HF.subgroupOf IF).index = 1 ∧ (HF.subgroupOf ZF).index = 1 ∧
    (IF.subgroupOf ZF).index = 1 ∧ iota C.hG C.θ 1 = 1 ∧
    tildeIota C.hG C.θ 1 = 1 ∧ j C.hG C.θ 1 = 1

/-- Apply the fixed-component count to the actual inclusion at the identity.
The double class is specified, as well as the number of representatives. -/
def UnitaryRationalFibreStatement : Prop :=
  DescentComponentsStatement → ∀ C : Chart,
    ∃ D : C.Inclusion, D.j = GaloisH1.onPoints (stableι C.hG C.θ 1) ∧
      (∀ y, y ∈ D.Y ↔ IsStableTransporter C.hG C.θ 1 y) ∧
      (∀ y : D.Y, C.returns y.val ↔ D.doubleClass y = D.doubleClass D.base) ∧
      ∃ B : DescentComponents D, B.i.range = geomFull C.hG C.θ 1 ∧
        Nat.card (fixedGroup (Gal ℚ) B.Q) = 1 ∧ Nat.card B.rational.range = 1 ∧
        B.rationalIndex = 1 ∧ Nat.card B.fibre = 1 ∧
        B.fibre = {D.doubleClass D.base} ∧
        ∀ R : Finset D.Y, Set.InjOn D.doubleClass (↑R) →
          D.doubleClass D.base ∈ D.doubleClass '' (↑R : Set D.Y) →
            Nat.card {y : R // C.returns y.val.val} = 1

end Langlands.Stabilization.Descent
