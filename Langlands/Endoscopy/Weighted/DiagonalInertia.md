# Inertia and Frobenius on the diagonal cover

Let \(B\) be the rational chart of a diagonal pencil over the finite field
\(k\), let \(G=\mu_n(K)\) for the splitting field \(K\), and put \(A=B^G\).
On both charts the finite morphism \(\operatorname{Spec} B\to\operatorname{Spec} A\)
is étale (`deck_etale`). For each maximal ideal \(Q\) of \(B\), `deckFrob`
is the unique \(\xi\in G\) satisfying
\[
  \xi\cdot x \equiv x^{\#(A/(Q\cap A))}\pmod Q \qquad (x\in B).
\]
This is arithmetic Frobenius acting on functions.

The assertions follow from the freeness in `DiagonalFibres` and the finite
Galois action and Dedekind rings of `DiagonalQuotient`. If an element is in
the inertia group of any proper ideal \(I\), its translate of the quotient
map \(B\to B/I\) agrees with the original map. Freeness gives the identity
(`deck_inertia`).

The finite projection to the parameter line makes \(A\) of finite type
over \(k\), and \(B\) is finite over \(A\). Thus closed points have finite
residue fields by Zariski's lemma. In particular, the residue extensions
there are separable. The module \(B\) is flat over \(A\) by torsion
freeness over a Dedekind domain. The Galois formula for the order of inertia
now gives ramification index one at every closed point, hence
unramifiedness there. The unramified locus is open and contains every
closed point, so it contains every prime. Flatness and finite presentation
over the Noetherian base give étaleness.

Finally, the arithmetic Frobenius of a finite group action over its
invariant ring exists at each prime with finite residue field.
Two lifts differ by an element of inertia, proving the uniqueness asserted
in `deckFrob_eq`.
