# Matching a single affine generic character on a tame cover

`kpAffineGenericMatch` proves `KPAffineGenericMatchStatement`. Work over a
nonarchimedean local field $F$ of characteristic zero containing a primitive
$n$th root of unity, with $n>0$ and $|n|_F=1$. Take the determinant twist
$\sigma$ of a central cocycle $K$ on $G=\mathrm{GL}_{m+1}(F)$ by the Hilbert
pairing or its inverse, with exponent $c$. Assume its diagonal restriction is
`torusPairing` for these data. Require a topological group structure with
continuous projection $p$ and a compact open subgroup $S$ on which $p$ is
injective. Assume $S$ consists of the $n$th powers of the lifts of elements
of the Iwahori radical $I^+$.

Fix a uniformizer and nontrivial residue additive character. Write $f_r$
for `affineGenericTest` with residue weights $r_i\ne 0$, and put
$\widetilde f=1_S(f_r\circ p)$. For a faithful coefficient character
$\epsilon$, set
$$
 L(x)=\sum_{a\in\mu_n(F)} f_{nr}(ax),\qquad
 T(y)=\sum_{a\in\mu_n(F)}\widetilde f(\iota(a)y)\epsilon(a).
$$
Here $ax$ uses scalar matrices, $\iota$ embeds the kernel and $nr$ denotes
componentwise multiplication by the image of $n$ in the residue field.
The function $L$ is `kpAffineRootSum`. The conclusion is
`KPStarOrbitalMatch` for $L,T$. For every $x$ with $x^n$ regular semisimple,
the cover orbital integral at the twisted star lift of $x$ times the Weyl
discriminant factor of $x^n$ equals the orbital integral of $L$ at $x$
times the factor of $x$, with the same regular right invariant quotient
measure on both sides.

## Proof

This follows by combining the tame power argument of `KPAffineMatching`
with the orbit computation in `KPAffineCoverOrbit`.

* When $x^n$ is regular elliptic and belongs to $I^+$, power inversion
  there and the elliptic power fibre theorem give a unique scalar root of
  unity $a$ with $ax\in I^+$. The affine form on the $n$th power scales by
  $n$, hence $L(x)=f_r(x^n)$. The star map is invariant under this scalar
  translation and on $ax$ agrees with the $n$th power of a lift. Thus its
  value lies in $S$, and only the identity term contributes to $T$. The
  discriminant factors agree by the coprime power formula. Outside $I^+$
  for $x^n$, both sums vanish. Integrating the pointwise identity along
  conjugates proves the elliptic case.
* When $x^n$ is regular semisimple and nonelliptic, $x$ is also regular
  semisimple and nonelliptic. The scalar translates in $L$ have vanishing
  constant terms, so the linear orbital integral vanishes. On the star
  orbit, `kpAffinePullback.orbit_sum` identifies $T$ with a constant times
  the projected affine test. The centralizers of $x$ and $x^n$ agree, so
  transporting the quotient measure reduces the cover integral to vanishing
  of the ordinary affine orbital integral at $x^n$.
