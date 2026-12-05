import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.GroupScheme.Rational.RootGaloisOrbits

/-! # Chevalley points and root-field lattice translations of a quasi-split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)

namespace IntegerValuationBuildingData

variable (B : IntegerValuationBuildingData v G)

/-- A point of the apartment of `B.S` is a Chevalley point if it is the unadjusted
Chevalley point `chevalleyPoint` of some Galois-compatible pinning, over some finite Galois
extension, whose torus represents the centralizer of `B.S`. -/
def IsChevalleyPoint (x : B.Apartment) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (_ : IsGalois k K) (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion),
    B.chevalleyPoint hv hH P hj hjc = x

section Lattice

variable {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)

/-- The root-field lattice condition of KP Proposition 7.11.4(2) on a real cocharacter `w` of
`B.S`. For every nondivisible relative root `a` and every absolute root `β` of the torus of
`P` over `K` restricting to `a`, the value `a(w)` is an integer multiple of the positive
generator `henselianValueStep` of the value group of the field of definition
`rootOrbitField` of `β`, for the prolongation of `v`. -/
def IsRootFieldLatticeTranslation (w : V B.S) : Prop :=
  ∀ a ∈ relativeRoots B.i, (∀ c ∈ relativeRoots B.i, 2 • c ≠ a) →
    ∀ β : roots (T := (CommGroupScheme.baseChange b).obj P.torus)
        (G := (GroupScheme.baseChange b).obj G) ((GroupScheme.baseChange b).map P.inclusion),
      (CommGroupScheme.baseChange b).map s ≫ β.val = characterLattice.baseChange b B.S a →
        ∃ n : ℤ, eval B.S a w = n * henselianValueStep hv hH (rootOrbitField k K P.inclusion β)

end Lattice

end IntegerValuationBuildingData

end Langlands.Geometry.Building
