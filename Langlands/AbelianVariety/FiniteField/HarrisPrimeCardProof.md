# Counting by decomposition groups

Let $K/F$ be a Galois extension of number fields, $φ:K\to\mathbb C$ an
embedding, and $W$ its prime. The map $g\mapsto φ\circ g$ identifies the
Galois group with the embeddings extending $φ|_F$. Indeed the map is
injective and the two finite sets have cardinality $[K:F]$. On the integers
of $K$ the prime of $φ\circ g$ is the inverse image of $W$ under $g$.
Consequently the extensions inducing $W$ correspond to its stabilizer.
`Ideal.card_stabilizer_eq` counts them by $e(W/w)f(W/w)$, with $w$ the prime
of $φ|_F$. For $F=\mathbb Q$ use the same argument over the ring $\mathbb Z$,
since all embeddings agree on $\mathbb Q$.

For the given number field $F$, choose an embedding inducing $w$ and extend
it to an embedding of a normal closure $K$ over $\mathbb Q$. Keep its prime
$W$ fixed. The proof partitions the embeddings of $K$ inducing $W$ by their
restrictions to $F$. Each embedding of $F$ inducing $w$ has an extension
inducing $W$ by `harrisPrime_liesOver_iff`, and the relative count applies
to this extension. Thus the absolute count $e_W f_W$ equals the desired
cardinality times $e(W/w) f(W/w)$. Multiplicativity in the tower and
cancellation of this positive integer give $e_w f_w$.
