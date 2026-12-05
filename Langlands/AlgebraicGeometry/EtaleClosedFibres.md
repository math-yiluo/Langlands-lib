# Étaleness of finite flat morphisms from their closed fibres

For a field \(k\) and a tower of rings \(k\to A\to B\),
`HasSplitRationalFibres k A B` means that for every \(k\)-algebra map
\(x\colon A\to k\), the \(k\)-algebra \(k\otimes_{A,x}B\) is isomorphic
to a finite product of copies of \(k\). The definition allows the empty
product, which is the zero ring.

SGA 1 uses the comparison of analytic and algebraic étaleness to restrict an
algebraized finite covering to the open set where it is étale. Split rational
fibres give an algebraic criterion for that step when the algebraized map is
finite and flat. [SGA 1, Exposé XII, Proposition 3.1(iii) and Théorème 5.1(c)](https://arxiv.org/pdf/math/0206203v2#page=260)

`etale_of_finiteFlat_of_formallyUnramified_closedFibres` applies to a finite
flat \(A\)-algebra \(B\) with \(A\) noetherian. If each closed fibre of \(B\)
is formally unramified, base change for Kähler differentials makes every
closed fibre of \(\Omega_{B/A}\) zero. This module is finite over \(B\), hence
finite over \(A\). If its annihilator were proper, a maximal ideal containing
it would give a zero fibre there. Nakayama's determinant argument then
produces an annihilator element congruent to \(1\) modulo that same maximal
ideal, a contradiction. Thus \(\Omega_{B/A}=0\). Finiteness over a noetherian
base gives finite presentation, so formal unramifiedness and flatness give
étaleness by `Algebra.Etale.of_formallyUnramified_of_flat`.

`etale_of_finiteFlat_of_formallyUnramified_rationalFibres` specializes the
criterion to a finite type \(k\)-algebra \(A\) over an algebraically closed
field \(k\). Each maximal quotient \(A/\mathfrak m\) is a finite extension of
\(k\) by Zariski's lemma and therefore isomorphic to \(k\). The proof
transports formal unramifiedness across the resulting tensor product
isomorphism. Finite products of \(k\) are formally unramified over \(k\), giving
`etale_of_finiteFlat_of_splitRationalFibres`.

`etale_of_finiteFlat_of_splitRationalFibres_app` applies the ring criterion to
the maps \(\Gamma(Y,U)\to\Gamma(X,f^{-1}U)\) for affine opens \(U\) of \(Y\).
It uses that \(f\) is affine and étaleness is local on the source and target.
