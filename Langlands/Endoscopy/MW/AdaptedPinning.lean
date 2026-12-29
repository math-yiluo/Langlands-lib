import Langlands.Endoscopy.MW.Parabolic
import Langlands.Endoscopy.MW.PinnedTwist
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots

/-! # Absolute pinnings adapted to a given rational parabolic pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW

attribute [local instance] starActionBaseChangeAffine

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "BG" => GroupScheme.baseChange b
local notation "BT" => CommGroupScheme.baseChange b

variable (K)

/-- A common torus over the ground field and an ambient chamber for the
given pair. The Levi has the induced simple roots on the same lattices. -/
structure AdaptedPinning (A : ParabolicPair G)
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom] where
  pin : GaloisPinningData F K G
  cochar : cocharacterLattice pin.torus
  parabolic : (Dynamic.parabolic (CommGroupScheme.groupHom cochar ≫ pin.inclusion)).IsRepresentedBy A.i
  centralizer : (Dynamic.centralizer (CommGroupScheme.groupHom cochar ≫ pin.inclusion)).IsRepresentedBy A.m
  dominant : ∀ r ∈ pin.base.support,
    0 ≤ pin.rootDatum.root' r (cocharacterLattice.baseChange b pin.torus cochar)
  torusMap : pin.torus.toGrp ⟶ A.M
  incl : torusMap ≫ A.m = pin.inclusion
  reductive : IsConnectedReductive ((BG).obj A.M)
  maximal : IsMaximalTorus (T := (BT).obj pin.torus) ((BG).map torusMap)
  I : Type
  [finite : Finite I]
  datum : RootDatum I (characterLattice ((BT).obj pin.torus))
    (cocharacterLattice ((BT).obj pin.torus))
  roots : IsRootDatumOf (T := (BT).obj pin.torus) ((BG).map torusMap) datum
  reduced : datum.IsReduced
  base : datum.Base
  embedding : SameTorusRootDatumEmbedding pin.rootDatum datum
  image : Set.range embedding.index =
    {r | pin.rootDatum.root' r (cocharacterLattice.baseChange b pin.torus cochar) = 0}
  simple : ∀ r, r ∈ base.support ↔ embedding.index r ∈ pin.base.support

variable {K}

attribute [instance] AdaptedPinning.finite

namespace AdaptedPinning

variable {A : ParabolicPair G} [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
  (p : AdaptedPinning K A)

/-- The geometric defining cocharacter on the common torus. -/
abbrev ν := cocharacterLattice.baseChange b p.pin.torus p.cochar

/-- The corresponding absolute pinning of the given Levi. -/
def levi : GaloisPinningData F K A.M where
  torus := p.pin.torus
  inclusion := p.torusMap
  isConnectedReductive := p.reductive
  isSplitTorus := p.pin.isSplitTorus
  isMaximalTorus := p.maximal
  rootIndex := p.I
  rootDatum := p.datum
  isRootDatum := p.roots
  isReduced := p.reduced
  base := p.base
  pinning := RootPinning.ofSplitMaximalTorus p.reductive p.pin.isSplitTorus _
    p.maximal p.datum p.roots p.base

end AdaptedPinning

/-- Every rational parabolic with its specified Levi admits a common
absolute root chart adapted to a rational defining cocharacter. -/
def AdaptedPinningStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (A : ParabolicPair G),
    letI := A.reductive.isAffineHom
    letI := A.levi.isConnectedReductive.isAffineHom
    Nonempty (AdaptedPinning K A)

end Langlands.Endoscopy.MW
