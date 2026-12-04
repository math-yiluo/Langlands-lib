# Normalized orders after base change of the maximal unramified field

For a finite valued intermediate extension \(L/F\) and an isomorphism
\(j:F^{\mathrm{sep}}\simeq L^{\mathrm{sep}}\) over \(L\), the two spectral
valuations compare elements of \(F^{\mathrm{sep}}\) in the same way. To
prove this, `sepClosureValuation_le_iff` restricts both relations to \(F\),
using the scalar tower for the upper relation, and applies uniqueness of
the valuative relation on an algebraic extension of a local field.

`inertiaFixedFieldMap_valuation_isEquiv` restricts the result to the
maximal unramified fields and uses the equivalence of their spectral and
integer-normalized valuations. The integer-ring map
`inertiaFixedFieldIntegerMap` is the restriction of the field map.

When the normalized unit order on \(L\) restricts to \(e\) times the order
on \(F\), `inertiaFixedFieldMap_order` proves the same formula on the
maximal unramified fields. Every unit of \(F^{\mathrm{ur}}\) has the value
of a unit from \(F\). Its image under the upper field map has the value
of the image of that base unit. The order comparison follows on these
base units, where the normalized orders are already known.

`sepClosure_addValuation_scale` also compares any finite geometric
value under \(j\). A nonzero element lies in a finite Galois
extension. Over the base normalization, its power by the degree
has the value of its norm. The equivalence of the two spectral
valuations gives the same equality for the upper normalization.
The scale formula on the norm, which lies in \(F^\times\), then
gives the scale formula on the original element. For \(e>0\),
`sepClosure_addValuation_depth_iff` restates this as
\(e r\le \nu_L(j x)\iff r\le \nu_F(x)\) for every \(x\) and every real \(r\),
the case \(x=0\) being trivial.

The inclusion of integer rings is local and therefore preserves residue
characteristic. An automorphism of the upper field fixing the lower field
preserves the spectral valuation over the original local field, so it
preserves the upper normalized integer order.

## Source

The relation \(v_L=e\,v_F\) between the normalized valuations of a finite
extension of complete discretely valued fields is Serre, *Local Fields*
(1979), Chapter I §4, printed p. 15. The uniqueness of the valuation
extension is Chapter II §2, Proposition 3 and Corollary 2, printed
pp. 28–29. The registered source is `serre-1979-local-fields` with SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 12.9.2
and its proof use the maximal unramified compositum in tame descent. The
registered source is `kaletha-prasad-2023-bruhat-tits-new-approach` with
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The extension of the scaling relation, from the normalized orders of
\(F\) and \(L\) to the two maximal unramified fields and their separable
closures, is derived. In the Lean statements it enters through the
hypothesis `IsRamificationIndex`.
