import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement
import Langlands.Global.Factors.CuspidalPairPoleStatement

/-! # Constant terms of `L²([GL_n])` orthogonal to the packets of one block shape

The induction step of the decomposition of `L²` along cuspidal data (Langlands; Arthur, Lemma 6;
Mœglin–Waldspurger, II.1.12): a vector of canonical `L²([GL_{r+1}])` whose constant terms along
the strictly smaller standard block parabolics vanish, and which is orthogonal to the
pseudo-Eisenstein packets of every cuspidal datum of a block shape, has vanishing constant term
along the parabolic of that shape. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- **The constant term along one standard block parabolic is detected by its cuspidal data.**
Let `y` be a vector of canonical `L²([GL_{r+1}])` and let `d : Fin k → ℕ` with
`∑ j, (d j + 1) = r + 1` give the ordered block shape `cuspidalDatumShape d hd` with blocks of
sizes `d j + 1`. Suppose that

* the constant term of `y` vanishes almost everywhere along the standard block parabolic of every
  ordered block shape whose cut set strictly contains that of `cuspidalDatumShape d hd` (the
  standard parabolics strictly contained in the block parabolic of the shape);
* `y` is orthogonal to the packet space `cuspidalDatumPacketSpace F r d hd S` for every family
  of cuspidal realizations `S j` of the blocks, each trivial on the positive split centre of its
  block.

Then the constant term of `y` along the standard block parabolic of `cuspidalDatumShape d hd`
vanishes almost everywhere. -/
def GeneralLinearCuspidalDatumConstantTermStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (y : Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))
    (k : ℕ) (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1),
    (∀ B : GeneralLinear.BlockShape (r + 1), (cuspidalDatumShape d hd).cuts ⊂ B.cuts →
      HasVanishingStandardBlockL2ConstantTerm F r y B) →
    (∀ S : ∀ j, CuspidalOperatorRealization F (d j),
      (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
      ∀ v ∈ cuspidalDatumPacketSpace F r d hd S, inner ℂ v y = 0) →
    HasVanishingStandardBlockL2ConstantTerm F r y (cuspidalDatumShape d hd)

end Langlands.Automorphic.DiscreteHeckeIsolation
