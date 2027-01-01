# Geometric chambers in the descent coordinates

`PrenormParameters.ParameterChambersStatement` asks for a `ChamberComparison C`
for every `Comparison M` over a number field. It is the positive-system part
of the identification in `ParameterPairs`.

## Positive roots and their transport

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.1, pp. 749–750, take the positive roots of the connected centralizer by
intersection with the ambient positive system. In `Induced` a single regular
cocharacter of the geometric ambient torus gives the frame's Borel as its
dynamic parabolic. The sign convention for positivity is strictly positive
pairing with that cocharacter. At each parameter one also imposes `active`,
the norm test with value minus one in type 3 and one otherwise. The set is
indexed by absolute roots with descended orbit sums. Thus every index over a
positive active restricted root is retained.

The Weyl action on indices is characterized by evaluation on the full torus.
If a representative of $w$ sends $t$ to $u$ by conjugation, the transformed
root at $u$ takes the original value at $t$. The Galois action uses the
geometric character lattice representation. `Chambers` includes compatibility
of these actions and simple transitivity of the connected Weyl corrections.
Its `based` field uses `M.base`, including the change of origin.

## Normalization

For any lifts of two parameter points, `carries` identifies `H.Carries` with
the point equation together with `MW.Frame.Aligned`. The latter asks for a
normalizer representative identifying the connected subgroups and preserving
the induced Borels. The point equation is retained separately because the
subgroups alone need not distinguish the points.

The last two clauses compare (2) and (3) of VII.1.1 with the normalization
in `ChamberParametersProof`. `H.Normalized` detects exactly `MW.Raw.Positive`.
The normalized value is the image of $r$ precisely when $r$ is positive and
lies in the same left cosets as the given raw pair. These clauses are required
on the entire space, independently of rational realizability. This formulation
uses the connected Weyl group of `Model.central_iff` and the lift-independent
chamber criterion in `MWChambers` to relate the two implementations.
