# Integral standard charts at conjugation-fixed places

`exists_fixedPlace_integralChart` starts with a split matrix chart that
identifies the completed basis lattice with the full matrix order over the
valuation ring. The place is fixed by CM conjugation. The extension from
the completion of the real subfield has ramification index one, \(2\) is
a unit, and the involution of the original algebra preserves integrality
of the basis coordinates.

The proof transports the completed involution through the split chart.
Its action on scalars is completed conjugation, so the Hermitian adjoint
description gives a Hermitian Gram matrix \(H\). Stability of the order
implies that \(H^{-1} E_{ij} H\) has integral entries for every matrix unit
\(E_{ij}\), by applying the adjoint to \(E_{ji}\).

Choose a fixed scalar \(a\) whose valuation equals the largest valuation
of an entry \(H_{ij}\), using ramification index one. Then \(G=a^{-1}H\)
has integral entries. The entry in position \((r,j)\) of
\(H^{-1} E_{si} H\) equals \((H^{-1})_{rs} H_{ij}\). Its integrality shows
that \(G^{-1}=aH^{-1}\) also has integral entries. The rescaling preserves
the Hermitian condition and the adjoint involution.

Unit norm normalization and integral Hermitian diagonalization put both
\(G\) and the standard antidiagonal Gram matrix in the identity form.
Composing the two integral basis changes gives a congruence from \(G\)
to the antidiagonal Gram matrix. The resulting chart preserves the
matrix order in both directions. The new adjoint acts on the \((i,j)\)
entry by conjugating the \((\operatorname{rev}j,\operatorname{rev}i)\)
entry.

This is the integral form comparison for the fixed-place part of the
standard unramified charts used by R. E. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*,
Invent. Math. **108** (1992), pp. 655–656. The integral congruence gives
the local self-dual lattice comparison needed here, as in the
unramified setting of Kottwitz, *Points on some Shimura varieties over
finite fields*, J. Amer. Math. Soc. **5** (1992), §7, pp. 395–396.
