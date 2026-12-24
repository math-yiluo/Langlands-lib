# Transport of the cocycle defining Δ_III₂

`Langlands.Endoscopy.Cover.deltaIIITwoCocycleTransport` proves
[`DeltaIIITwoCocycleTransportStatement`](FiniteDescent.md). The comparison of embeddings
comes from Langlands and Shelstad, *On the definition of transfer factors* (1987), §3.5,
opening paragraph (p. 27 of the Library PDF). In the [matrix formulation](../TransferFactor/DeltaIIITwo.md),
`IsDeltaIIITwoCocycle` expresses this comparison, while `IsDualCocycle` separately expresses
the 1-cocycle law. The theorem transports each condition for an arbitrary function `a`.

Write $U(t)=t\circ e_Y^{-1}$ for `dualTransport eY`. The proof uses the following results
from [the transport of χ-data embeddings](ChiEmbeddingTransportProof.md).

* Apply `chiEmbeddingTransport` to `P, P'` in `L.group` and to `PH, PH'` in `D.group`.
  Each application uses the corresponding equality of base supports and the same agreement
  of χ-data on the stabilizers of characters. This gives equivalences for both splittings
  and for both χ-data embeddings with the matrices $c_G,c_H$ fixed. The same witnesses
  work in both directions because $j'\circ U=j$ gives
  $$c_H(w)=j(a(w))\,c_G(w)\quad\Longleftrightarrow\quad
    c_H(w)=j'(U(a(w)))\,c_G(w).$$
* The dual action precomposes a character with the action of the inverse Galois element.
  Thus `IsPairingTransport.dualTransport_galois` gives
  $U(w\cdot t)=w\cdot U(t)$, where the two actions use $q$ and $q'$ respectively.
* For each $w,w'$, equivariance and multiplicativity rewrite the transported cocycle
  equation as
  $$U(a(ww'))=U\bigl(a(w)\,(w\cdot a(w'))\bigr).$$
  By `dualTransport_symm_dualTransport`, transport along $e_Y^{-1}$ is a left inverse
  of $U$. Injectivity therefore identifies this equation with the original cocycle law.
