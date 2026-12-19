# Determinant comparison in Jordan descent

`jordanDeterminant` proves `JordanDeterminantStatement`. This is the linear
argument underlying the discriminant computation in Waldspurger, *Lemme
fondamental pondéré tordu*, §4.4, pp. 145–146. See
[JordanDeterminant](JordanDeterminant.md) for the normalization and the
interpretation of the two absolute values.

## Scalar estimates

Let the residue characteristic be $p$. Suppose the series with terms
$x^n/(n+1)!$ converges. Legendre's formula at powers of $p$ gives
$(p-1)v_p((p^k)!)+1=p^k$. If $|x|^{p-1}\ge |p|$, the terms with
$n=p^k-1$ have norm at least one, contradicting convergence to zero.
Thus the estimate `norm_rootExpSlope_sub_one_lt` from
`RootExponential` applies and the sum has norm one.

For the moving part suppose $u^{p^n}\to1$ and $z\ne1$ has order dividing
$m$ prime to $p$. Both $u$ and $z$ have norm one. Every power of an element
within distance strictly less than one of one stays in that ball. If $uz$
were in the ball, $z^{p^n}$ would also belong to it for sufficiently large
$n$. The sum of the first $m$ powers of this last root of unity would be
within distance strictly less than one of $m$, a unit. The geometric sum
identity would then force $z^{p^n}=1$, contradicting coprimality. Hence
$|1-uz|=1$.

## Passing from scalar estimates to determinants

The proof gives the algebraic closure the spectral norm, then completes it.
The completion is algebraically closed by density. For a pair of commuting
operators, each eigenspace of the first is stable under the second, so a
nonzero eigenspace contains a common eigenvector. Tensor induction extends
the given linear tests to this field. Applying a linear functional taking
value one on the chosen vector gives the scalar convergence hypotheses.
Multiplication over all characteristic roots, with multiplicity, proves the
unit determinant assertions. Base change preserves the determinant and the
field embedding preserves the norm.

## The two quotients

On $Q=W/\ker A$ write $q$ for projection, $a:Q\to W$ for the injective map
induced by $A$, and $r$ for a linear left inverse to $a$. Shifting the
exponential series shows that $B-1$ kills $\ker A$. The operator
$S(qx)=r(Bx-x)$ has the divided exponential series for the endomorphism of
$Q$ induced by $A$. Uniqueness of scalar sums shows both that $S$ commutes
with this endomorphism and that $B-1=aSq$. The first scalar estimate gives
$|\det S|=1$, so $\ker(1-B)=\ker A$. The induced map of $1-B$ has the
same absolute determinant as the induced map of $A$, even when both
those determinants vanish.

On $V/i(W)$ the first $m$ powers of $T$ sum to zero, since their sum on
$V$ takes values in the fixed space. Thus a common eigenvector for
$1-UT$ and $T$ has $T$-eigenvalue different from one and is also an
eigenvector for $U$. The second scalar estimate gives a unit determinant
for $1-UT$ on this quotient. In particular its kernel on $V$ lies in
$i(W)$, where it is exactly $i(\ker A)$. Finally, multiplicativity for an
invariant subspace applied to the image of $i(W)$ in $V/\ker(1-UT)$ gives
the claimed comparison, identifying the successive quotients by linear
equivalences.

## Imported estimates

`Langlands.Endoscopy.Weighted.RootExponential` supplies the scalar disk
`rootExpDisk`, its series `rootExpSlope`, the convergence theorem
`hasSum_rootExpSlope`, the strict unit estimate `norm_rootExpSlope_sub_one_lt`,
and `norm_natCast_eq_one_of_not_dvd` for integers prime to the residue
characteristic. These are the only external exponential estimates used here.
