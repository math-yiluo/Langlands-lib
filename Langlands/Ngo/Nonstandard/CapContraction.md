# Contractions on a free cap module

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.7, proof of
Proposition 7.7.4, restricts a free presentation to a strict local base
and splits off a constant part of the Tate space. The following algebraic
construction detects this constant factor by endomorphisms. It is a
variation of the tensor factor argument in that proof.

Let `F` be a field and write $A=\bigwedge_F W$. Fix an $A$-linear
isomorphism $\mu:A\otimes_F E\to M$. For a covector $d$ on $W$,
`capContraction μ d` transports left contraction on the first factor
to an $F$-linear operator $D$ on $M$. No grading on $E$ is needed.

* `capContraction_tmul` computes $D$ on a pure tensor in this presentation.
* `capContraction_generator` gives
  $D(w\cdot x)+w\cdot D(x)=d(w)x$, with $w$ acting through its image in
  $A$. Tensor induction reduces this to the recursion for contraction in
  the Clifford algebra of the zero form.
* `capContraction_commutes` applies when an operator on $M$ is induced
  by a pair of linear maps on $W$ and $E$, with the first preserving
  $d$. Contraction commutes with the induced exterior map by induction
  on scalars, sums and left multiplication by a generator. Tensor
  induction then proves commutation on $M$.

Thus an invariant covector for a local action yields a commuting
operator even if a larger group does not preserve the covector.
