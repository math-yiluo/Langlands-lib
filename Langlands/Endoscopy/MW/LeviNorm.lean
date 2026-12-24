import Langlands.Endoscopy.MW.WeylParameters
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.Endoscopy.TwistedTransferFactor.NormTransport

/-! # Inclusion of Levi norms and descent of the square of classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor GaloisPointComparison

variable {F : Type u} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J}

namespace LeviNorm

/-- The maps needed from an inclusion of twisted spaces. -/
structure Inclusion (α : G ≅ G) (β : M ≅ M) where
  i : M ⟶ G
  z : rationalPoints G
  twist : β.hom ≫ i = i ≫ (adjointAt α z).hom

local notation "b" => toAlgebraicClosure F
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

namespace Inclusion
variable (L : Inclusion α β)

def rational (p : rationalPoints M) : rationalPoints G := rationalPoints.map L.i p * L.z

abbrev linear := rationalPoints.map ((GroupScheme.baseChange (b)).map L.i)

def geometric (p : rationalPoints (geometricGroup M)) : rationalPoints (geometricGroup G) :=
  L.linear p * baseChangeBasePoint (b) G L.z

end Inclusion

variable [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]

/-- The same quotient of the geometric tori, allowing conjugation of both
pinnings and simultaneous translation of the origins by `u` and `ξ(u)`. -/
def Aligned (L : Inclusion α β) (R : Inclusion θ φ)
    (n : NormChart (geometricTwist β) (geometricTwist φ))
    (N : NormChart (geometricTwist α) (geometricTwist θ)) : Prop :=
  ∃ (s : rationalPoints n.P.torus.toGrp ≃* rationalPoints N.P.torus.toGrp)
    (r : rationalPoints n.Q.torus.toGrp ≃* rationalPoints N.Q.torus.toGrp)
    (x : rationalPoints (geometricGroup G)) (y : rationalPoints (geometricGroup H))
    (u : rationalPoints N.P.torus.toGrp),
    (∀ t, r (n.ξPoints t) = N.ξPoints (s t)) ∧
    (∀ t, L.linear (n.sourceT t) = x⁻¹ * N.sourceT (s t) * x) ∧
    (∀ v, R.linear (n.targetT v) = y⁻¹ * N.targetT (r v) * y) ∧
    L.geometric n.e = (rationalTwist (geometricTwist α)).conj x (N.sourceT u * N.e) ∧
    R.geometric n.e' = (rationalTwist (geometricTwist θ)).conj y (N.targetT (N.ξPoints u) * N.e')

/-- Compatibility of a single torus diagram with the coefficient action. -/
def Descends (n : NormChart (geometricTwist β) (geometricTwist φ)) : Prop :=
  ∀ σ, CarriesDiagram n n (gal M σ) (gal J σ)

/-- The correspondence in rational coordinates, restricted to strong source points. -/
def D (n : NormChart (geometricTwist β) (geometricTwist φ))
    (δ : rationalPoints J) (p : rationalPoints M) : Prop :=
  p ∈ normFiber n δ ∧ StronglyRegular β p

end LeviNorm

/-- The morphism of twisted spaces attached to a rational Levi chart. -/
def LeviSpace.normInclusion (L : LeviSpace α) : LeviNorm.Inclusion α L.origin.actM where
  i := L.m
  z := L.origin.z
  twist := by
    rw [ParabolicPair.m, ← Category.assoc, L.origin.restrictM, Category.assoc,
      L.origin.restrictP, Category.assoc]

open LeviNorm

/-- The forward square on geometric classes, its equivariance, and its
restriction to rational pairs on the common strongly regular locus. -/
def LeviNormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J}
    (L : Inclusion α β) (R : Inclusion θ φ)
    (n : NormChart (geometricTwist β) (geometricTwist φ))
    (N : NormChart (geometricTwist α) (geometricTwist θ)),
    n.WeylCompatibility → N.WeylCompatibility → Aligned L R n N →
    (∀ δ p, n.Related δ p → N.Related (R.geometric δ) (L.geometric p) ∧
      classImage N (R.geometric δ) = Set.range (fun g =>
        (rationalTwist (geometricTwist α)).conj g (L.geometric p))) ∧
    (∀ σ, let g := rationalConjugate F (AlgebraicClosure F)
      (∀ p, g G σ (L.geometric p) = L.geometric (g M σ p)) ∧
      (∀ δ, g H σ (R.geometric δ) = R.geometric (g J σ δ)) ∧
      (CarriesDiagram n n (g M σ) (g J σ) → ∀ δ,
        g M σ '' classImage n δ = classImage n (g J σ δ) ∧
        ((classImage n δ).Nonempty →
          g G σ '' classImage N (R.geometric δ) = classImage N (g H σ (R.geometric δ))))) ∧
    (Descends n → ∀ δ p, n.Related (baseChangeBasePoint (toAlgebraicClosure F) J δ) p →
      InvariantClass β p ∧ InvariantClass α (L.geometric p)) ∧
    (∀ δ p, p ∈ normFiber n δ → L.rational p ∈ normFiber N (R.rational δ)) ∧
    (∀ δ p, D n δ p → StronglyRegular α (L.rational p) → D N (R.rational δ) (L.rational p))

end Langlands.Endoscopy.MW
