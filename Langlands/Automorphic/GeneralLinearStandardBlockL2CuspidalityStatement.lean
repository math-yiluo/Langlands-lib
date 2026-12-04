import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Automorphic.StandardBlockConstantTermFamily
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeneralLinear
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # `L²` cuspidality of `GL_n` along the standard block parabolics

The vanishing of the constant term of a vector of canonical `L²([GL_{r+1}])` along the standard
upper block parabolic of an ordered block shape, and the statement that vanishing along all these
standard parabolics implies cuspidality (vanishing along every proper rational parabolic). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory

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

/-- **Vanishing constant term along a standard block parabolic.** The vector `y` of canonical
`L²([GL_{r+1}])` has almost everywhere vanishing constant term along the standard upper block
parabolic of the ordered block shape `B`: for every proper rational parabolic `P` of `GL_{r+1}`
whose subgroup functor is the block parabolic `blockParabolic (standardBlockWeight B.cuts)`,
the period of the representative of `y` on the positive quotient over the rational quotient of
the unipotent radical of `P` (`properParabolicPositivePeriod`, with the canonical split component)
vanishes for almost every point of the norm-one adelic group. -/
def HasVanishingStandardBlockL2ConstantTerm (F : Type) [Field F] [NumberField F] (r : ℕ)
    (y : Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))
    (B : GeneralLinear.BlockShape (r + 1)) : Prop :=
  ∀ P : ProperRationalParabolic
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)),
    P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin (r + 1)) (CommRingCat.of F)
      (standardBlockWeight B.cuts) →
    properParabolicPositivePeriod F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        parabolicDynamic (isConnectedReductive_generalLinear F (Fin (r + 1)))
        (canonicalTorus F _) (canonicalComponent F _) P ((canonicalL2Equiv F _).symm y)
      =ᵐ[(Measure.haar : Measure (normOneSubgroup F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))] 0

/-- **Standard block parabolics detect `L²` cuspidality of `GL_n`.** Let `y` be a vector of
canonical `L²([GL_{r+1}])` whose constant term along the standard upper block parabolic of every
ordered block shape of `r + 1` vanishes almost everywhere. Then `y` lies in the cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule`: its constant terms along all proper rational parabolic
subgroups, standard or not, vanish almost everywhere. -/
def GeneralLinearStandardBlockL2CuspidalityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (y : Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))),
    (∀ B : GeneralLinear.BlockShape (r + 1), HasVanishingStandardBlockL2ConstantTerm F r y B) →
    y ∈ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1)))

end Langlands.Automorphic.DiscreteHeckeIsolation
