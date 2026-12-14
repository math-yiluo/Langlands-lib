# Extension tensors in the relative chart

The common multiplier chart uses field factors of a tensor algebra. The extension chart uses a tensor product at each original CM place. `RelativeCM.upperCoefficients` gives the ring equivalence between these descriptions for each place of the real subfield, as needed for the comparison of similitudes in Clozel §6.1, pp. 282–285.

Let $M$ be the product of CM completions in one fibre and $L$ the common scalar algebra over the rational completion $k$. `pack` sends $M\otimes_k L$ to its field coordinates. The inverse followed by distribution of the tensor product over the finite product and the common scalar equivalence gives `upperCoefficients`. It sends the coordinates of $m\otimes s$ at a place $w$ to $m_w\otimes e_L(s)$.

`pack_tmul` expresses a pure tensor as the product of the extended coefficient and the scalar from the common extension. The relative action fixes the former and acts by the transported generator on the latter, giving `pack_action`. Conjugation on the same tensor acts on $m$ alone by construction.
