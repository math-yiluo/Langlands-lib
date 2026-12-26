# The ordinary discrete trace inside the invariant expansion

Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 149–150, (3.4.8)–(3.4.9), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 95–96, (4.3.19)–(4.3.21), distinguish the trace on the discrete spectrum from the invariant distribution that also contains proper Levi terms. `HeckeSimpleSpectrumStatement` is an internal comparison of the two sets of labels needed for that distinction. It applies before the lower degree argument can eliminate any proper terms.

## Two sets of pairs

Fix the ordinary inputs `I` of `HeckeFull`. For a finite set of places \(V\) containing the prescribed bad places, write \(A_V\) for `I.occurring V`. A pair of infinitesimal and outside Hecke characters belongs to \(A_V\) if it selects an isotypic part of the canonical discrete spectrum with a nonzero outside fixed vector. For an ordinary adelic discrete model `P`, put
\[
 B_V=A_V\cup\{(\nu,c): S.\mathrm{part}(d,V,\nu,c)\ne 0\}.
\]
The second condition concerns the coefficient function on the index set of the virtual spectrum. A proper Levi can contribute there even when the discrete selection is empty. Conversely, the first set retains the discrete selection even if the total coefficient vanishes.

`Model` uses the identity automorphism, trivial character and the levels and norms of `I`. Its inputs include realization of the virtual trace on each pair, canonical discrete trace class for the group and its proper inducing Levis, trivial split centre subgroup, the ordinary normalizations of the auxiliary character, linear action and intertwiner, and sphericality off the initial set. `Factorizes` requires the value on an outside double coset of each character in \(A_V\) to be the finite product of its one-place values. The local Satake converse in `I` then gives a compatible family realizing the character. For pairs in \(B_V\setminus A_V\) a compatible realization is an explicit additional input. `Model.display` uses these families on the union.

## Independence of the discrete trace

`Model.discrete` uses \(B_V\) at every level. The partition theorem applies because all discrete selections are included and the infinity norms are common. On \(A_V\), separation of local classes gives `family_eq`. If a pair in the larger display selects an isotypic part, that part itself witnesses membership in \(A_V\). This proves `parts_eq` for every radius and every fibre of any map on global spherical classes. `isTrace_iff` applies the trace predicate to the identical set of parts, including its closed span and the compression of the integrated right action. Canonical trace class gives `traceClass` for these compressions.

## The full trace

`Reads` asks for the ordinary character dictionary of `HeckeDictionary` on each test at each nonnegative radius. The test equivalence is obtained from the identity chart and preserves the function. Triviality of the split centre gives zero invariant height, so the height space has volume one. `Model.radius` applies the display realization with `HeckeCanonical.bounds` and identifies its radius form with the given component's invariant form by the dictionary.

The statement takes the display realization theorem and its auxiliary laws as hypotheses. It combines these results with uniqueness of the discrete trace form. For every grouped class and radius there is exactly one linear form that gives the discrete trace on the original selection and the sums of **ordinary** operators on the larger display. The full invariant expansion on that display is a separate conclusion at nonnegative radius. No vanishing of the proper terms is assumed or concluded.
