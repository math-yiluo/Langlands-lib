# Integer-valued homomorphisms on split torus points

Let \(T\) be a split torus over a field \(L\), let \(U\) be an \(L\)-scheme
and let \(s\in T(U)\). For every group homomorphism
\(w:\Gamma(U,\mathcal O_U)^\times\to\mathbb Z\), the theorem
`IsSplitTorus.exists_cocharacter_pairing_characterEval` gives a cocharacter
\(\nu\) of \(T\) with
\[
  \langle\theta,\nu\rangle = w(\theta(s))
  \qquad\text{for every character } \theta \text{ of } T .
\]

The typical use takes \(U=\operatorname{Spec}F\) for a nonarchimedean local
field \(F\) over \(L\) and \(w\) the normalized valuation on \(F^\times\).
Then \(\nu\) is the cocharacter recording the valuations of the coordinates
of the point \(s\in T(F)\).

## Proof

Fix an isomorphism \(T\cong\mathbb G_m^I\) with \(I\) finite. Let
\(\pi_i\) be the coordinate characters and \(\nu_i\) the coordinate
cocharacters, transported to \(T\). The relation
\(\sum_i \nu_i\circ\pi_i=\mathrm{id}_T\) gives
\(\theta=\sum_i\langle\theta,\nu_i\rangle\,\pi_i\) in the character lattice.
Character evaluation at \(s\) is additive in the character, so
\(\theta(s)=\prod_i\pi_i(s)^{\langle\theta,\nu_i\rangle}\). The cocharacter
\(\nu=\sum_i w(\pi_i(s))\,\nu_i\) then satisfies
\(\langle\theta,\nu\rangle=\sum_i\langle\theta,\nu_i\rangle\,w(\pi_i(s))
=w(\theta(s))\).
