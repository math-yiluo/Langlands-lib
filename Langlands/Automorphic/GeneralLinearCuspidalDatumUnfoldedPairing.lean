import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement

/-! # The unfolded pairing of a cuspidal datum with a constant term of `L²([GL_n])`

For a proper rational parabolic `P` of `GL_{r+1}`, this module defines the group `P(F)` of its
rational points inside the norm-one adelic group `GL_{r+1}(𝔸)¹`, the function
`h₀(proj H(g)) φ(g)` of a section `φ` and a profile `h₀` of a cuspidal datum on
`GL_{r+1}(𝔸)¹`, and the integrand of the unfolded pairing of this function with the constant
term of a vector of canonical `L²([GL_{r+1}])` along `P`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)

/-- The rational points `P(F)` of a proper rational parabolic `P` of `GL_{r+1}`, as a subgroup of
the norm-one adelic group: the principal norm-one points lying in the adelic points of the
subgroup functor of `P`. -/
def generalLinearParabolicRationalNormOne (P : ProperRationalParabolic GLG) :
    Subgroup (normOneSubgroup F GLG) :=
  rationalNormOneSubgroup F GLG ⊓
    (AdelicSubgroupPoints.adelicPoints F GLG P.val.val).comap (normOneSubgroup F GLG).subtype

/-- The rational points of `P` form a discrete subgroup of the norm-one adelic group, since they
lie in the discrete group of principal norm-one points. -/
theorem isDiscrete_generalLinearParabolicRationalNormOne (P : ProperRationalParabolic GLG) :
    IsDiscrete (generalLinearParabolicRationalNormOne F r P : Set (normOneSubgroup F GLG)) :=
  (isDiscrete_rationalNormOneSubgroup F GLG).mono fun _ hx => hx.1

variable {F r} {k : ℕ} (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1)

/-- The function `g ↦ h₀(proj H(g)) φ(g)` on the norm-one adelic group of `GL_{r+1}`, read
through the matrix comparison `GeneralLinearGroupPoints.adelicHomeomorph`, whose sum over
`P(F) \ GL_{r+1}(F)` is the pseudo-Eisenstein packet `cuspidalDatumPacket d hd φ h₀`. -/
def cuspidalDatumNormOneProfile (φ : AdelicGL F (r + 1) → ℂ) (h₀ : (Fin k → ℝ) → ℂ)
    (g : normOneSubgroup F GLG) : ℂ :=
  let x := GeneralLinearGroupPoints.adelicHomeomorph F (r + 1) (g : AdelicGroupPoints F GLG)
  h₀ (cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd x)) * φ x

/-- The integrand of the unfolded pairing: the complex conjugate of
`cuspidalDatumNormOneProfile d hd φ h₀` times the constant term of `y` along `P`
(`properParabolicPositivePeriod` of the representative of `y`, with the canonical split
component), at a point of the norm-one adelic group. -/
def cuspidalDatumUnfoldedIntegrand (P : ProperRationalParabolic GLG)
    (y : Lp ℂ 2 (canonicalMeasure F GLG)) (φ : AdelicGL F (r + 1) → ℂ)
    (h₀ : (Fin k → ℝ) → ℂ) (g : normOneSubgroup F GLG) : ℂ :=
  starRingEnd ℂ (cuspidalDatumNormOneProfile d hd φ h₀ g) *
    properParabolicPositivePeriod F GLG parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1)))
      (canonicalTorus F _) (canonicalComponent F _) P ((canonicalL2Equiv F _).symm y) g

end Langlands.Automorphic.DiscreteHeckeIsolation
