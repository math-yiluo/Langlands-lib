# Deeper translated Moy–Prasad groups as small open normal subgroups

The module `Langlands.Geometry.Building.KPMoyPrasadDeeperNormalBasis` states
`MoyPrasadDeeperNormalBasisStatement`. It makes the Moy–Prasad depth groups
into arbitrarily small compact open normal subgroups. Together with the
parabolic factorization of `MoyPrasadParabolicDecompositionStatement` (module
`KPMoyPrasadParabolic`), these are the small subgroups with Iwahori
decomposition used for Jacquet modules.

## Setting

The data are a nonarchimedean local field `F` of any characteristic, an affine
group scheme `G` over `F` and parahoric building data `P : ParahoricBuildingData G`.
`P` supplies connected reductivity and a maximal split torus. The last datum is
a supplied centralizer filtration `Zf : P.CentralizerFiltration`. The hypotheses
are:

* `P.SatisfiesApartmentAxioms`;
* `Zf.SatisfiesFiltrationAxioms`;
* `Zf.IsDoubleRootCommutatorFriendly`, the commutator condition for the
  multipliable root blocks (module `KPMoyPrasadDoubleRootStatement`);
* `Zf.IsOpenFiltration`: every `Z(F)_r` is open in `Z(F)`.

`G(F)` carries `rationalPointTopology F G.X`, the topology of rational points
induced from `F`.

## Statement

Let `x : P.Apartment`, `g ∈ G(F)` and `r : NNReal`. Write `c` for
conjugation `y ↦ g y g⁻¹` (`MulAut.conj g`). Let `B` be the family of
subgroups

`B = { g P_{x,s} g⁻¹ : s > r }`, with `P_{x,s} = Zf.moyPrasad x s`,

indexed by `s ∈ Set.Ioi r`. The statement asserts that
`CompactOpenNormalBasis K0 B` holds for both

* `K0 = g P_x g⁻¹`, the translated parahoric `(P.parahoricAt x).map c`; and
* `K0 = g P_{x,r} g⁻¹`, the translated depth-`r` group.

By the definition of `CompactOpenNormalBasis` in `SmallSubgroupPredicates`, this
means two things. Every member of `B` is contained in `K0`, normal in `K0`,
open and compact in `G(F)`. And the members of `B` form a basis of the
neighbourhood filter of `1` in `G(F)`. So every identity neighbourhood contains
some `g P_{x,s} g⁻¹` with `s > r`.

Every member has depth `s > r ≥ 0`, so `s > 0`. The weak-depth clause of
`HasParabolicDepthFactors` in `KPMoyPrasadParabolic` therefore covers every
member of `B`. It uses the same translated Levi and opposite unipotent
radicals with the factor families taken at depth `s`. This statement makes no
factorization claim of its own.

## Source and derivation

* Moy and Prasad, *Jacquet functors and unrefined minimal K-types*,
  `moy-prasad-1996-jacquet`, SHA-256
  `d05b14b4af3a903aa076866169bef1969c33b7ae93be1dd15e40912e3ab2c905`.
  Theorem 2.2, p. 101, uses a sequence of open compact subgroups with Iwahori
  decomposition that is a fundamental system of neighbourhoods of the
  identity. §3.2, p. 103, states that the depth groups are open normal
  subgroups of the parahoric. It also defines the groups at `y = g·x` as
  `g G_{x,r} g⁻¹`. Theorem 4.2, p. 106, gives their Iwahori decomposition for
  `r > 0`.

The statement is derived and specialized to supplied filtrations. Openness
comes from openness of the centralizer filtration and root-centralizer
generation. Compactness comes from the compact parahoric. Normality in the
parahoric comes from the double-root commutator condition. Separation comes
from `⋂_s P_{x,s} = 1`. Conjugation by `g` is a homeomorphism of `G(F)`, so
it carries all four properties to the translates. A decreasing separated
family of open subgroups inside a compact group is cofinal at the identity.
Hence the tail `s > r` is again a basis. Normality in the depth-`r` group
follows from normality in the parahoric, since `P_{x,s} ⊆ P_{x,r} ⊆ P_x`.

The statement concerns the supplied filtration `Zf` and its translates. It
asserts no equality with the character-defined groups of Moy–Prasad §3.2 and
no independence of the chosen apartment point.
