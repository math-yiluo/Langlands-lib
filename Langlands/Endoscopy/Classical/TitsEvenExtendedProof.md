# Pinned conjugation on the full even orthogonal Levis

`Langlands.Endoscopy.ClassicalTits.Even.extendedActionStatement` proves
[`ExtendedActionStatement`](TitsEvenExtended.md) for every $p$-adic field $F$,
$m\geq 0$ and $d\in F^\times$. In the full group $\mathrm O_{2m+2}$, the
prescribed representatives between extended Levi charts act on the connected
factor by the pinned action and fix the reflection on the right.

The conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Section 1.2, p. 17, extends the Levi when the connected parabolic is stable
under the normalizer of the Borel pair. Section 1.7, pp. 23–24, puts the
involution $\varepsilon$ on the right in the determinant $-1$ lift. We use
the middle exchange of Appendix A.3, p. 141. The chart formulas below are
consequences of these choices in the Library's matrix model.

## Which Levis contain the reflection?

In the rational model, [`parabolicComponentStatement`](EvenOrthogonalParabolicComponentProof.md)
identifies stability of a standard flag $s$ with the absence of a wing or
with $s$ having last cut $m$. In the stable case the Levi is the union of
$M^\circ(s)$ and $M^\circ(s)\varepsilon$. In the unstable case it equals
$M^\circ(s)$. Thus one can write its members as $y\varepsilon^b$ with
$y\in M^\circ(s)$ and $b$ a Boolean, allowing `true` only for stable flags.
This includes $m=0$, when the last cut is necessarily zero.

The isomorphism $e$ of [`fullComparison`](TitsEvenFullComparisonProof.md)
carries this Levi onto `fullM s`. Choose $\varepsilon$ in the matrix group
by [`epsilon`](TitsEvenEpsilonProof.md). Its matrix `epsilonMatrix m` also
represents the image under $e$ of the rational reflection, so the elements
agree. On $M^\circ(s)$ the underlying matrices of $e$ and
[`leviEquiv`](EvenOrthogonalLeviProof.md) agree at every pair of coordinates
`coord m i`, `coord m j`. These exhaust all entries by `coordEquiv`.
Consequently $e(y\varepsilon^b)$ has connected factor `leviEquiv F s y`
and the same right factor $\varepsilon^b$. Surjectivity of `leviEquiv` and
injectivity of $e$ give the converse for every connected matrix factor.

## Commutation in split coordinates

Let $K$ be a characteristic-zero field over $F$ containing $r$ with $r^2=d$.
The reading in `fullFrame` applies the field embedding entrywise and then
conjugates by the splitting basis. Both operations are multiplicative and
injective. The reading of $\varepsilon$ is the pinned matrix $N(\tau)$ of
$\tau=$ `swapLast (m + 1)`.

Suppose the permutation underlying $a$ fixes the last axis. By injectivity,
only this axis maps to the last one, so $a\tau=\tau a$ as signed
permutations, even if $a$ changes its sign. By `row_comp` the two matrix
products have identical occupied rows in every column. To compare the
entries, `Extended.matrix_commutes` uses the [monomial product formula](TitsMatrixProof.md).
The crossing count of $\tau$ is zero at each axis, since its only flip is
at the last index and its permutation is the identity. Thus every column
coefficient of $N(\tau)$ is one. For $N(a)$ the coefficients of paired
columns are a sign $(-1)^c$ and its inverse, hence equal. The exchange of
those two middle columns leaves their coefficients unchanged. This proves
$N(a)N(\tau)=N(\tau)N(a)$, and injectivity of the reading gives
$g\varepsilon=\varepsilon g$ for every $g$ reading as $N(a)$.

## The two chart formulas

For either chart, [`actionStatement`](TitsEvenActionProof.md) supplies a
representative with the prescribed reading that conjugates the connected
factor $x$ to the specified $y$. Injectivity identifies it with the given
$g$. In a block chart the index $m$ is at least the last cut, so
`Corresponds` forces its underlying permutation to fix $m$. The output
has GL coordinates `B.act` and residual action `evenResidualAction z`.
In a wing chart following the cut $m$ the last-axis condition is explicit.
For opposite wings the extra left factor $\tau$ preserves the underlying
permutation, and the connected output still has coordinates `B.act`.

In both cases $g^{-1}$ commutes with $\varepsilon$, so

$$g(x\varepsilon^b)g^{-1}=(gxg^{-1})\varepsilon^b=y\varepsilon^b.$$

This proves `ExtendedBlockConjugates` and `ExtendedWingConjugates` without
restricting the component of $g$.
