# Equivariant roots of tame neutral points

`Langlands.Ngo.Local.tameNeutralRoot` proves `TameNeutralRootStatement`.
Let $p$ be the given equivariant tame neutral character, and let $n$ be a
period of the lattice action $s$ with $n$ nonzero in $k$. To preserve both
multiplication and equivariance, the construction chooses compatible
residues for all the roots before lifting them to the field.

## The residual character

Put $N=1+s+\cdots+s^{n-1}$. Freeness of the lattice implies
$\ker(nN)=\ker N$, and `cyclicSum_zero_iff` identifies this kernel with
the preimage of the torsion in the coinvariants. By neutrality, $p(x)$ is
an integral unit for every $x$, and its leading coefficient $r(x)$ is one
on this kernel. The algebraically closed field clause of `imageDual` applied
to $nN$ therefore gives a character $\chi$ of the lattice satisfying
$\chi(nNx)=r(x)$. In `tame_residue_root` the choice $b(x)=\chi(Nx)$ gives

$$
b(x)^n=r(x),\qquad b(sx)=b(x),\qquad b|_{\ker N}=1.
$$

The middle equality uses $Ns=N$.

## The unique lift

For a power series $a$ of constant coefficient $b^n$, with $b\in k^\times$,
the polynomial $X^n-a$ has a simple root $b$ modulo the maximal ideal.
The derivative at any lift of $b$ has nonzero constant coefficient
$nb^{n-1}$. Hensel's lemma supplies a root, and uniqueness in the given
residue class gives `powerSeries_root`. Via `Coordinates.integerEquiv`
and injectivity of `integralUnit`, `tame_unit_root` transports this result
to an element of valuation zero in $F^\times$ with prescribed leading
coefficient.

`exists_tameNeutral_root` lifts each $p(x)$ with the chosen leading
coefficient $b(x)$. Uniqueness gives preservation of the identity and
multiplication. By `tame_rotation`, rotation of an integral unit preserves
its valuation and leading coefficient. Equivariance of $p$ and invariance
of $b$ thus give the same power and leading coefficient for $\sigma(q(x))$
and $q(sx)$. Uniqueness gives their equality. Finally, the lifted character
$q$ is neutral because $b$ is trivial on $\ker N$.
