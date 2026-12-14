# Towers of unramified field maps

For local fields $K,L,M$, suppose maps from $K$ to $L$ and $M$ preserve normalized valuations. If a continuous map $L\to M$ makes the triangle commute, `UnramifiedMap.ofTriangle` shows that it too preserves normalized valuations. Indeed, each value in $L$ occurs on an element from $K$. Continuity gives a valuative extension, so equality of values with this element persists in $M$.

`transport` conjugates an unramified map by the homeomorphic field identifications of `SmallCopy`. The resulting integer maps in a tower give `integer_tower` by composition. The generic fibre isomorphism for the first map respects the middle integer algebra by its pure tensor formula. Applying it under the tensor product and then using the generic fibre of the second map yields `towerEquiv` from $(\mathcal O_L\otimes_{\mathcal O_K}K)\otimes_{\mathcal O_L}\mathcal O_M$ to $M$. The pure tensor formula is `towerEquiv_tmul`.
