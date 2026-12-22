# Maximality of the signed unitary split diagonal

For a quadratic field extension $E/F$ with $F$ of characteristic zero and
nontrivial automorphism $c$, `isMaximalSplitTorus_diagonalTorus` proves
maximality for the diagonal of the signed unitary group. It pairs each of
the first $n$ entries with its inverse in reverse order, with an additional
middle entry $1$ in odd size.

`extendParameter` pulls a multiplicative parameter on the identity test over
$F$ back to the identity test over $E$. The point formula for base change
and naturality of global sections on spectra identify the rational matrix
of a cocharacter which becomes diagonal of weights $m_i$ after splitting.
At $t$ its diagonal entries are the images of $t^{m_i}$ in $E$.

Apply this formula to $t=2$. In the signed adjoint the two signs on each
diagonal entry cancel, and the automorphism fixes the ground field. Thus
unitarity forces $2^{m_i}2^{m_{d-1-i}}=1$. The same equality holds in the
rationals by characteristic zero, so opposite indices have opposite
weights. For a cocharacter of the regular centralizer, the splitting and
weights come from `exists_split_weights`. Faithfully flat descent identifies
the cocharacter with the signed diagonal cocharacter of those weights.

A split torus containing the diagonal centralizes its regular cocharacter.
The preceding argument places every cocharacter of this larger torus in
the split diagonal. `IsSplitTorus.range_le_of_cocharacters` gives inclusion
on all test schemes. Lifting through the represented diagonal gives an
inverse to the original inclusion, as both maps into the ambient group are
monomorphisms. This also works for rank zero.
