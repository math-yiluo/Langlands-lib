# Finite-field occurrence at the given period

`VirtualFiniteOccurrenceStatement` is an intermediate implication in the
construction of a virtual Frobenius. It assumes `HondaTateExistenceStatement`.
Let the finite field have order $p^r$ and let $z$ be nonzero. Suppose that
$z^s=\pi t$ for a positive integer $s$, a Weil number $\pi$ of weight one
for $p^{rs}$ and a factor $t$ such that both $t$ and its inverse become
algebraic integers after multiplying by the same integer coprime to $p$.

There then exist an abelian scheme over the given finite field and a unit in
its prime-local endomorphism ring such that every rational polynomial
annihilating Frobenius followed by the unit also vanishes at $z$. This
formulation concerns the whole twisted power and allows other roots. It
does not assert that a simple summand or a polarization has been chosen.

The implication combines the Weil root and matrix construction with ordinary
Honda–Tate existence over the original field. The positive power is used in
the arithmetic input alone, so the construction preserves the period.
