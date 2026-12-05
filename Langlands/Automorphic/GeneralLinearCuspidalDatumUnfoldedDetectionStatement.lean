import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedPairing
import Langlands.Global.Factors.CuspidalPairPoleStatement

/-! # Constant terms of `L²([GL_n])` detected by the unfolded pairings of cuspidal data

The constant term of a vector of canonical `L²([GL_{r+1}])` along the standard block parabolic
`P` of a block shape vanishes almost everywhere if its constant terms along the strictly smaller
standard block parabolics vanish and its unfolded pairings with all functions
`h₀(proj H(g)) φ(g)` of the cuspidal data of the shape vanish (Mœglin–Waldspurger, proof of
II.1.12 with I.3.4). -/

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

/-- **The constant term along a standard block parabolic is detected by unfolded pairings.**
Let `y` be a vector of canonical `L²([GL_{r+1}])`, let `d : Fin k → ℕ` with
`∑ j, (d j + 1) = r + 1`, and let `P` be a proper rational parabolic whose subgroup functor is the
block parabolic of the shape `cuspidalDatumShape d hd`. Suppose that

* the constant term of `y` vanishes almost everywhere along the standard block parabolic of every
  ordered block shape whose cut set strictly contains that of `cuspidalDatumShape d hd`;
* for every family of cuspidal realizations `S j` of the blocks, each trivial on the positive
  split centre of its block, every section `φ` of the datum and every smooth compactly supported
  profile `h₀`, the integrand `cuspidalDatumUnfoldedIntegrand d hd P y φ h₀` (the conjugate of
  `h₀(proj H(g)) φ(g)` times the constant term of `y` along `P`) is integrable on a fundamental
  domain of `P(F)` in the norm-one adelic group, with integral zero.

Then the constant term of `y` along `P` vanishes almost everywhere on the norm-one adelic
group. -/
def GeneralLinearCuspidalDatumUnfoldedDetectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (y : Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))
    (k : ℕ) (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1),
    (∀ B : GeneralLinear.BlockShape (r + 1), (cuspidalDatumShape d hd).cuts ⊂ B.cuts →
      HasVanishingStandardBlockL2ConstantTerm F r y B) →
    ∀ P : ProperRationalParabolic
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)),
      P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin (r + 1)) (CommRingCat.of F)
        (standardBlockWeight (cuspidalDatumShape d hd).cuts) →
      (∀ S : ∀ j, CuspidalOperatorRealization F (d j),
        (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
        ∀ (φ : AdelicGL F (r + 1) → ℂ) (h₀ : (Fin k → ℝ) → ℂ),
          IsCuspidalDatumSection d hd S φ → ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
          IntegrableOn (cuspidalDatumUnfoldedIntegrand d hd P y φ h₀)
              (LeftCosetSpace.fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
                (isDiscrete_generalLinearParabolicRationalNormOne F r P)) Measure.haar ∧
            ∫ g in LeftCosetSpace.fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
                (isDiscrete_generalLinearParabolicRationalNormOne F r P),
              cuspidalDatumUnfoldedIntegrand d hd P y φ h₀ g ∂Measure.haar = 0) →
      properParabolicPositivePeriod F
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
          parabolicDynamic (isConnectedReductive_generalLinear F (Fin (r + 1)))
          (canonicalTorus F _) (canonicalComponent F _) P ((canonicalL2Equiv F _).symm y)
        =ᵐ[(Measure.haar : Measure (normOneSubgroup F
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))] 0

end Langlands.Automorphic.DiscreteHeckeIsolation
