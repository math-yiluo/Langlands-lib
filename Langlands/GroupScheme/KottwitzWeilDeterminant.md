# Recovering the determinant and Hasse sign from Weil indices

`KottwitzHilbert.compare_weil_diagonal` concerns two unit-weight lists
of equal length over a nonarchimedean local field of characteristic
different from two in universe zero. Suppose the Weil index of the first
diagonal form equals a fixed sign $s$ times that of the second for every
nontrivial unitary additive character.

Write $A,B$ for the products of the weights and $a,b$ for the two Hasse
invariants. By `Theta.weilIndex_weightedSumSquares`, cancellation of the
common power of the one-dimensional index gives

$$
\gamma(A,\psi)a=s\gamma(B,\psi)b
$$

for normalized indices. Apply this also at $\psi_t$ for each $t\ne0$.
By `Theta.normalizedWeilIndex_scale` and nonvanishing, the two Hilbert
symbols $(A,t)$ and $(B,t)$ agree. Thus $(A/B,t)=1$ for all $t$.
`LocalClassField.exists_hilbertSymbol_eq_neg_one` forces $A/B$ to be a
square. Taking its square root as a unit gives $A=Bu^2$.

The normalized indices therefore agree by `Theta.normalizedWeilIndex_mul_sq`.
Cancelling one such index gives $a=sb$, hence $s=ab$.
