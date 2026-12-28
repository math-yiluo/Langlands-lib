# Pinned dual groups and the roots of ordinary Lie endoscopy

Let \(S\) be the quasi-split inner form of \(G\) and \(H\) the endoscopic
group of an `OrdinaryContext` \(C\). Write \(\ell\) for its isomorphism
from the cocharacter lattice of the pinned torus of \(H\) to that of \(S\).

`OrdinaryContext.HasPinnedDualGroups` takes the two realization conditions
from `OrdinaryContext.PinnedDuality` in `LieTrace.OrdinaryUnit` and allows
an arbitrary inner form \(G\). On the ambient side it asks for a pinned
complex dual group with its splitting and torus compatible with \(C.jH\)
via \(\ell\). On the endoscopic side it asks for connectedness of the
fiber at the identity and a pinned complex dual group realizing the
splitting with torus embedding \(C.jH\). The based root datum
identifications are part of `Cover.PinnedDualGroup`. This is an additional
geometric input to an ordinary context.

## Root compatibility

`HasPinnedDualGroups.carriesRoots` applies the argument of
`TransferFactor.WeilRootCorrespondenceProof` to the two realizations.
For a root \(\beta\) of \(H\), compatibility on positive coroots and
passage to negatives give an ambient root \(\alpha\) with
\(\ell(\beta^\vee)=\alpha^\vee\). In the endoscopic dual group choose a
normalizer representative of the reflection in \(\beta^\vee\). The
inclusion of dual groups, compatibility of torus embeddings and the
centralizer condition on the ambient torus realize its action by an
ambient Weyl element. The invariant root form argument
`pairing_eq_of_equiv` then gives
\[
  \langle\beta,y\rangle=\langle\alpha,\ell y\rangle
\]
for **every** cocharacter \(y\), with this same \(\alpha\).
This proves `CarriesRoots` from `LieKernel.OrdinaryRoots`. When \(G=S\),
the equality supplies the remaining field of `PinnedDuality`, so the
two realization conditions together are equivalent to that predicate.

## Transport of the character lattice

`carriesRoots_iff_isRootSubpairing` works for every ordinary context.
The character isomorphism from \(H\) to \(S\) can be taken to be the
inverse of the transpose of \(\ell\). The transpose identity identifies
the transported pairing with the ambient pairing. The evaluation equality
above identifies the transported root, while the coroot identity uses
\(\ell\) directly. These are exactly the fields of
`TransferFactor.IsRootSubpairing` for the transported root pairing, with
the identity reindexing on \(H\). Conversely, given any character
isomorphism furnishing this subpairing, evaluate the equality of pairings
on the transported root and \(\ell y\) and use the two root identities
at the index provided by the subpairing.
