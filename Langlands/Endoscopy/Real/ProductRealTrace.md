# Common scales from a compact formula for trace characters

`Discrete.common_of_trace` gives a sufficient criterion for the common
scales of the two fields in the proof of AGIKMS, Lemma E.3.1. It uses
actual irreducible unitary Hilbert representations of a Lie group of
Harish-Chandra class. It retains a hypothesis on the compact restriction
of their trace characters. The model for that hypothesis is Kaletha–Mezo,
arXiv:2605.06922v1, Corollary 4.4.5, p. 21, for the connected semisimple
case. A torus factor can use a single term.

`Cartan.Slice` maps regular coordinates to Harish-Chandra regular group
elements, with the first argument of the product understood to be fixed.
It takes translation by the scalar $a(z)$ to multiplication by a specified
element of the group centre. Only the behavior on regular coordinates is
prescribed. `Cartan.Restriction` asks that this central element act on the
representation space by the packet scalar `D.centre x z`. It also asks
that **every** representative of the trace satisfying
`IsRegularCharacterFunction` obey the given formula on this slice.
For a parameter chamber $C$ and a nonempty finite set $W$ of substitutions,
the formula is

$$
 \Theta(\mathrm{point}(t))=q\sum_{w\in W}
  \frac{\mathrm{numerator}(C.\mathrm{place},k,wt)}{\mathrm{roots}(wt)}
 \qquad(q\ne 0).
$$

The constant may incorporate the first factor and the discrete series sign.
`Terms` requires fixed inversion parity on $W$ in type D. No assertion
that an arbitrary such set is a real Weyl group is needed.

`Restriction.character` obtains a representative using
`Langlands.Archimedean.harishChandraRegularCharacter` for a maximal compact
subgroup and a Haar measure. The central covariance of that representative,
the given action on vectors and the translation property of the slice give
the scalar law. `Terms.evaluate` expands the finite sum by zero outside
$W$. Since the resulting coefficient function is oriented and has a
nonzero coefficient, `Terms.exists_ne` applies `Chamber.nonvanishing`.
This supplies all three properties required by `Cartan.Character`.

`Discrete.common_of_trace` uses `Discrete.chamber` and one representation
with these properties for each discrete presentation, then applies
`Discrete.common_of_cartan` with the direct sum and marked image inputs.
Identifying packet members and proving their compact formula remain
necessary for the application. The criterion concerns common scales for
the corrected tests and does not assert global automorphic realization.
