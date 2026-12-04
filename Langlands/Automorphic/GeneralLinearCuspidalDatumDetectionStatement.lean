import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Global.Factors.CuspidalPairPoleStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Detection of the noncuspidal spectrum of `GL_n` by cuspidal data

Langlands' decomposition of `L²` along cuspidal data, in the form of a detection criterion: a
vector of canonical `L²([GL_{r+1}])` orthogonal to the pseudo-Eisenstein packet spaces of all
cuspidal data of proper standard Levi subgroups is cuspidal. -/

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

/-- **Detection by cuspidal data.** Let `y` be a vector of canonical `L²([GL_{r+1}])`. Suppose
that for every block shape with `k > 1` blocks of sizes `d j + 1` and every family of cuspidal
realizations `S j` of the blocks, each trivial on the positive split centre of its block,
`y` is orthogonal to the packet space `cuspidalDatumPacketSpace F r d hd S`. Then `y` lies in
the cuspidal subspace. -/
def GeneralLinearCuspidalDatumDetectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (y : Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))),
    (∀ (k : ℕ) (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1)
        (S : ∀ j, CuspidalOperatorRealization F (d j)),
        1 < k → (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
        ∀ v ∈ cuspidalDatumPacketSpace F r d hd S, inner ℂ v y = 0) →
    y ∈ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1)))

end Langlands.Automorphic.DiscreteHeckeIsolation
