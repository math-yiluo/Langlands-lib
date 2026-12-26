# Conjugacy of cyclic infinitesimal isometries

`Langlands.Endoscopy.SplitBC.cyclicConjugacy` proves
`CyclicConjugacyStatement`. Write $Q$ for the matrix of the form,
$d$ for the defining dimension, $X$ for a cyclic nilpotent in the Lie
algebra and $Y=Y_1$ for the opposite simple sum with the prescribed
nonzero coefficients. The argument below is algebraic over the given
characteristic zero field.

## From a cyclic basis to a similitude

For $d>0$ choose $v$ with $X^{d-1}v\ne0$. The vectors $X^jv$ for
$0\le j<d$ form a basis. In a linear relation, multiplying by
$X^{d-1-j}$ isolates the coefficient of index $j$ once the lower
coefficients have vanished. The same construction applies to $Y$ by
`splitCentralizer`. Comparing the two shift matrices gives an invertible
$P$ with $XP=PY$.

Put $D=Q^{-1}P^tQP$. Symmetry or skew symmetry of $Q$ makes $D$
self-adjoint for $Q$. The infinitesimal isometry equations for $X,Y$
imply $DY=YD$. By `Principal.commute_poly`, $D$ is a polynomial in $Y$.
Its positive degree part factors as a commuting multiple of $Y$, hence
is nilpotent. Its constant coefficient $a$ is nonzero by invertibility,
so $D=a(1+N)$ for a self-adjoint nilpotent $N$ commuting with $Y$.

The proof constructs polynomials $p$ with $(1+x)p^2=1+z$ and $z$
divisible by arbitrarily high powers of $x$. Start at $p=1$ and replace
$p$ by $p(1-z/2)$. The new error is $z^2((1+z)/4-1)$, so each step
gains at least one order. Evaluating at $N$ gives $R=p(N)$ satisfying
$(1+N)R^2=1$. Termwise evaluation shows $R$ is self-adjoint and commutes
with $Y$ and $N$. Thus $S=PR$ satisfies
$$ XS=SY,\qquad S^tQS=aQ. $$
In dimension zero the identity matrix and multiplier one suffice.

## Removing the multiplier and comparing representatives

Taking determinants gives $(\det S)^2=a^d$. In odd dimension $d=2n+1$,
put $s=\det S/a^n$. Then $s^2=a$ and $s^d=\det S$, so $s^{-1}S$
is an isometry of determinant one.

For the symplectic form, $T(a)=\operatorname{diag}(I_n,aI_n)$ has
multiplier $a$. Inspecting the support of each opposite simple vector
gives $Y_aT(a)=T(a)Y$. Only the middle subdiagonal entry crosses the
two halves. Thus $ST(a)^{-1}$ conjugates $Y_a$ to $X$ and preserves $Q$.
Conversely, the coefficients of every $Y_a$ stay nonzero, so the
maximal index follows from `splitCentralizer` and invariance of power
vanishing under conjugation.

If $a/a'=t^2$, use the same construction with $X=Y_a$ and
$S=t^{-1}T(a)$ of multiplier $a'$. For necessity in positive rank,
let $g$ conjugate $Y_{a'}$ to $Y_a$. Then
$A=T(a')^{-1}g^{-1}T(a)$ commutes with $Y$ and
$a'A^tQA=aQ$. Its polynomial expression in $Y$ and `Principal.power`
show that its diagonal is constant, say $u$, and its last column is
zero above the diagonal. The first row, last column entry of the form
equation therefore gives $a'u^2=a$. This proves the square criterion.
In odd type and in rank zero the representatives are independent of the
parameter.

## Public lemmas

Three auxiliary results in the namespace
`Langlands.Endoscopy.SplitBC.CyclicConjugacy` are public for reuse.
`weight_ne_zero` states that every coefficient produced by
`principalWeight` from nonzero coefficients is nonzero.
`representative_power` states that a power of `principalRepresentative`
vanishes exactly when the exponent is at least the defining dimension.
`power_eq_zero_iff` states that two elements in the same adjoint orbit
have the same vanishing powers.
