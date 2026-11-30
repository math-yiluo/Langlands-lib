# A pinned Chevalley group attached to a based reduced root datum

The module works in `Langlands.GroupScheme.SplitExistence.ChevalleyData`.
Let `P : RootDatum J X Y` be an integral root datum with characters `X` and
cocharacters `Y`, and let `b : P.Base` be a base. Let `k` be a field. Integral
Chevalley data require `J`, `X`, `Y` and `k` to lie in one universe `u`. The
hypotheses are those of the Library's existence results for Chevalley groups:
`[Finite J]`, `[P.IsReduced]` and `[Module.Finite ℤ X]`. The pinning also uses
`[Module.Free ℤ X]`. The Library's transport `chevDatum k P` of `P` to the
character and cocharacter lattices of `D(X)` and the theorem
`ChevGroup.isRootDatumOf` assume it.

The module constructs, for every such based datum, a connected reductive group over
`k` with a pinning on its split maximal torus `D(X)`. The pinning's root datum is
identified with `P` and its simple indices are those of `b`. This is the existence
half of the classification of pinned split reductive groups over a field by based
reduced root data.

## Relation to the pinned model of a given pinning

`SplitPinning.chevalleyPinning` (in `PinnedChevalleyModel`) pins a Chevalley group
built on the actual based root datum of a pinning `p` that is already given. It
cannot produce a group for an abstract based datum, because its input is `p`. The
pinning `ChevGroup.splitPinning` here has the same fields, with `p.rootDatum`
replaced by `P` and `p.base` by `b`. Its input is any Chevalley group
`M : D.ChevGroup k` for Chevalley data `D : ChevalleyData P b`.

## The transported datum and base

- `isReduced_chevDatum` proves that the transport `chevDatum k P` of `P` to the
  character and cocharacter lattices of `D(X)` is reduced. The character map of
  `chevDatumEquiv k P` is a linear equivalence. It therefore reflects linear
  independence of a pair of roots, and it carries the relation
  \(\alpha_j=\pm\alpha_i\) in `P` to the transported roots. `PinnedChevalleyModel`
  uses the same argument for the actual root datum of a given pinning.
- `support_map_chevDatumEquiv` proves that the base `b.map (chevDatumEquiv k P)`
  has support `b.support`. The equivalence is the identity on root indices, so
  Mathlib's `RootPairing.Base.support_map_eq` gives the claim.

## The pinning

The instance `ChevGroup.isAffineHom_H` records that the structure morphism of the
group `M.H` of a Chevalley group is affine (the field `affine`).

`ChevGroup.splitPinning M : SplitPinning M.H` has the following fields:

- the torus is `Tk k`, the diagonalizable group `D(X)`, embedded by the torus
  morphism `M.t`. It is split by `isSplitTorus_Tk` and maximal by
  `M.isMaximalTorus`;
- the root indices are `J`. The root datum is `chevDatum k P`, which is the actual
  root datum of `(M.H, D(X))` by `M.isRootDatumOf`, and it is reduced by
  `isReduced_chevDatum`;
- the base is `b.map (chevDatumEquiv k P)`;
- the trivialization at a simple index `a` composes
  `LocalSplitCell.gaLieEquiv k` with `RelativeRoot.representedRootLieEquiv` for the
  root map `M.u a`. The second equivalence uses `M.hasNoHigherRoots_charOf a` and
  `M.represents_root a`.

The lemmas unfold it:

- `ChevGroup.splitPinning_base_support` and `ChevGroup.splitPinning_simple_iff`:
  the simple indices are exactly those of `b`;
- `ChevGroup.splitPinning_root`: the root at `a` is the character
  `charOf k (P.root a)` of `D(X)`;
- `ChevGroup.splitPinning_coroot`: the coroot at `a` is
  `cocharEquiv k P (P.coroot a)`;
- `ChevGroup.splitPinning_toLinearMap`: the pairing is the lattice pairing
  `latticePairing (Tk k)` of `D(X)`;
- `ChevGroup.splitPinning_rootVector`: the pinning vector at a simple root is the
  differential of `M.u a` at the standard epsilon vector, because `gaLieEquiv` sends
  one to `VectorGroup.standardEpsilon`.

## Identification with `P`

`ChevGroup.splitPinningEquiv M` is the root pairing equivalence
`(chevDatumEquiv k P).symm` from the pinning's root datum to `P`.

- `ChevGroup.splitPinningEquiv_indexEquiv`: it is the identity on root indices.
- `ChevGroup.splitPinningEquiv_weightMap_charOf`: it sends the character
  `charOf k x` of `D(X)` to `x`. This is `RootPairing.Equiv.weightEquiv_symm_weightMap`
  for `chevDatumEquiv k P`, together with `charEquiv_apply`.
- `ChevGroup.splitPinning_base_map`: it carries the pinning's base to `b`. Mapping
  along an equivalence that is the identity on indices keeps the support, which is
  `b.support`. In Mathlib a `RootPairing.Base` is determined by its support, since
  its other fields are propositions.

## The chosen group

- `basedLieData P b` is integral Chevalley Lie data for `(P, b)`, chosen from
  `nonempty_chevalleyLieData P b`.
- `basedChevGroup k P b` is a Chevalley group over `k` for those data, chosen from
  `ChevalleyData.nonempty_chevGroup`.
- `basedGroup k P b` is its group scheme over `Spec k`.
- `basedPinning k P b` is `ChevGroup.splitPinning` of that Chevalley group. It
  requires `[Module.Free ℤ X]`.

All lemmas about `ChevGroup.splitPinning` apply to `basedPinning`. The choices made
here are not canonical. This file does not compare different choices. For two
pinnings of groups over `k` and a root pairing equivalence of their root data that
matches simple indices, the Library theorem `pinnedIsomorphism` gives a unique
pinned isomorphism lifting it.

## Sources

- Brian Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*,
  Panoramas et Synthèses 42–43 (2014), Theorem 6.1.16(2) (Existence Theorem) and
  Theorem 6.1.17 (Isomorphism Theorem), pp. 196–197. Pinned split reductive groups
  correspond to based root data. Registered as
  `conrad-2014-reductive-group-schemes`, SHA-256
  `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.

The module is the field case of the existence statement in pinned form, for reduced
data with finitely many roots. It is derived from the Library results named above:
`nonempty_chevalleyLieData`, `ChevalleyData.nonempty_chevGroup`,
`ChevGroup.isRootDatumOf`, `ChevGroup.isMaximalTorus` and the root-map facts used by
`SplitPinning.chevalleyPinning`.
