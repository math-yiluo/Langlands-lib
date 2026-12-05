import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedPairing
import Langlands.Global.Factors.CuspidalPairPoleStatement

/-! # Unfolding of the pseudo-Eisenstein packets of a cuspidal datum of `GL_n`

A pseudo-Eisenstein packet of a cuspidal datum whose blocks are trivial on their positive split
centres is a continuous function with a class in canonical `L²([GL_{r+1}])`, and its inner
product with any vector `y` unfolds to an integral over `P(F) \ GL_{r+1}(𝔸)¹` against the
constant term of `y` along the block parabolic `P` (Mœglin–Waldspurger, II.1.10 and the proof of
II.1.12). -/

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

/-- **Unfolding of a pseudo-Eisenstein packet against `L²([GL_n])`.** Let `d : Fin k → ℕ` with
`∑ j, (d j + 1) = r + 1`, let `S j` be cuspidal realizations of the blocks `GL_{d j + 1}`, each
trivial on the positive split centre of its block, let `φ` be a section of the datum and `h₀` a
smooth compactly supported profile. Then there are a continuous rational-invariant function `f`
equal everywhere to the packet `cuspidalDatumPacket d hd φ h₀`, a vector `v` of canonical
`L²([GL_{r+1}])` that is the class of `f`, and a constant `c > 0` such that, for every proper
rational parabolic `P` whose subgroup functor is the block parabolic of the shape
`cuspidalDatumShape d hd` and every vector `y`, the integrand `cuspidalDatumUnfoldedIntegrand`
(the conjugate of `h₀(proj H(g)) φ(g)` times the constant term of `y` along `P`) is integrable on
a fundamental domain of `P(F)` in the norm-one adelic group, and
`⟪v, y⟫ = c · ∫ conj(h₀(proj H(g)) φ(g)) y_P(g) dg` over that fundamental domain. -/
def GeneralLinearCuspidalDatumPacketUnfoldingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r k : ℕ)
    (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1)
    (S : ∀ j, CuspidalOperatorRealization F (d j)),
    (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∀ (φ : AdelicGL F (r + 1) → ℂ) (h₀ : (Fin k → ℝ) → ℂ),
    IsCuspidalDatumSection d hd S φ → ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
    ∃ (f : ContinuousRationalFunctions F (r + 1))
      (v : Lp ℂ 2 (canonicalMeasure F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))
      (c : ℝ), 0 < c ∧
      (∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f g =
        cuspidalDatumPacket d hd φ h₀ g) ∧
      IsCanonicalGeneralLinearFormClass F r v f ∧
      ∀ P : ProperRationalParabolic
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)),
        P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin (r + 1)) (CommRingCat.of F)
          (standardBlockWeight (cuspidalDatumShape d hd).cuts) →
        ∀ y : Lp ℂ 2 (canonicalMeasure F
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))),
          IntegrableOn (cuspidalDatumUnfoldedIntegrand d hd P y φ h₀)
            (LeftCosetSpace.fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
              (isDiscrete_generalLinearParabolicRationalNormOne F r P)) Measure.haar ∧
          inner ℂ v y = (c : ℂ) *
            ∫ g in LeftCosetSpace.fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
              (isDiscrete_generalLinearParabolicRationalNormOne F r P),
              cuspidalDatumUnfoldedIntegrand d hd P y φ h₀ g ∂Measure.haar

end Langlands.Automorphic.DiscreteHeckeIsolation
