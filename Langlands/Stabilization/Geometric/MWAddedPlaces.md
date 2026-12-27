# The local comparison on the places added to \(V\)

`Langlands.Stabilization.Geometric.MWAddedPlacesStatement` applies
`UnramifiedLeviTransferStatement` to a splitting model indexed by the
actual added finite places. It supplies the `LocalModel` used for a
Levi datum in the passage to a larger level. The sources are Arthur,
*A stable trace formula I. General expansions*, §5, Conjecture 5.1
and Assumption 5.2, pp. 68–71, §8, (8.1)–(8.2) and Proposition 8.1,
pp. 105–108, and §10, pp. 139–141
(`arthur-stable-trace-formula-I`). For the ordinary comparison of
hyperspecial choices see Mœglin and Waldspurger (MW),
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.2(1)
and VI.5.5, pp. 694 and 697
(`moeglin-waldspurger-2016-twisted-stabilization-2`).

## Places and rows

Take a number field, two ordinary settings \(M,G\), finite sets of
places \(V\subsetneq W\) admissible at \(V\) for both settings, and an
elliptic relevant datum \(D\) of \(M\) unramified outside \(W\).
`AddedModel` has a bijection from the places of a splitting model \(Y\)
to the finite places \(v\) with \(v\in W\setminus V\). The model
identifies ramification of the chosen datum of the unramified Levi
system with failure of `M.IsUnramifiedAt D v` at some such place.
The latter definition tests whether each local inertia element has a
lift acting trivially on the dual endoscopic group.

At \(v\), `PlaceRows` supplies a closed embedding from \(M^*_v\) to
\(G^*_v\). `regularIn` tests an auxiliary index of `TransferSetup`.
Its projection must come from a point on the source torus of an
admissible isomorphism. The image on the target torus must have torus
centralizer in \(M^*_v\) and its image under the embedding must have
torus centralizer in \(G^*_v\). A supplied map sends these indices to
singleton endoscopic classes in \(Y\). The regular rows used for germ
reduction are its image.

For each model Levi \(L\) the germ hypothesis extends equality on
these rows to the entire singleton. At ramification the hypotheses
are vanishing of the endoscopic expression and a permutation of
ordinary classes preserving the weighted values and multiplying the
transfer factor on each regular row by a scalar different from one.
These are the cancellation inputs of §8. The model includes splitting
on both sides of (8.2) and a surjection at the full set of added places
identifying the two aggregate values with the prescribed ones.

## Weighted input and conclusion

For a place \(v\) at which \(D\) is unramified, `FundamentalAt`
requires the equality of the transferred weighted value and the
endoscopic expression in \(Y\) for every \(L\) and every indicated
regular generator. There are two hypotheses, one for added places
outside \(V_{\rm fund}\), the other for added places in
\(V_{\rm fund}\). The latter is empty when
\(V_{\rm fund}\subseteq V\). In the smaller range each such identity
requires its own justification. In the unramified elliptic local
setting with good position and compatible measures the relevant
weighted input is MW, vol. 1, II.4.1–4, pp. 300–304
(`moeglin-waldspurger-2016-twisted-stabilization-1`).

In an application one must identify \(M\) as the appropriate Levi,
the given embeddings as the Levi embeddings, the local models and
indices as the arithmetic orbital coordinates and the values as the
normalized ones. The map of generators need not be injective. Coverage
for the comparison is expressed by the germ hypothesis. Global
ellipticity alone does not imply local ellipticity. The statement
neither proves the weighted lemma nor asserts that II.4.4 applies
without checking its local hypotheses.

The conclusion gives a `LocalModel` on all places of \(Y\), identifies
the datum's ramification flag with failure of unramifiedness outside
\(V\), and gives (8.2) on every datum class. In particular the
transferred value vanishes for a datum unramified outside \(W\) that
ramifies outside \(V\).
