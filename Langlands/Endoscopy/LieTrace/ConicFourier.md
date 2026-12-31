# Fourier images of levels and local symmetry

Write $A$ for the pairing Fourier transform with the given additive Haar
measure, $B_s f(y)=f(s^{-1}y)$ for `scalarDilation` and $P_n=D\circ B_{p^n}$
for `dilates`, where the powers of $p$ tend to zero. `pow_dilate` and
`dilates_shift` identify the powers of $B_p$ and their shift on the forms.

## The two support directions

Fourier inversion in `exists_pos_bicharacterFourier_bicharacterFourier`
gives $A^2f(y)=Cf(-y)$ with $C\ne0$. Thus $A^4=C^2$ times the identity,
which proves surjectivity (`onto`). Let $L$ be a compact open additive
subgroup. Its annihilator $U$ is an open neighborhood of zero.
If $f=Ab$ has support in $U$, `Tempered.HoweGerm.onLattice` with scalar
one shows that $Af$ is invariant under the annihilator of $U$. This
annihilator contains $L$ by symmetry of the pairing. Applying the
invariance at $-y$ with shift $-z$ for $z\in L$ and using inversion gives
$b(y+z)=b(y)$. This proves `localRange`.

In the other direction `BicharacterFourier.Internal.bicharacterFourier_eq_zero`
puts the support of every $A f$ for an $L$-invariant $f$ in the common
compact set $U$. The tube lemma applied to scalar multiplication on
$\{0\}\times U$ puts all the dilated supports inside a prescribed neighborhood
of zero for all sufficiently large indices. `shrink` proves this for any
common compact bound.

## Actions on the two sides

The argument of `Tempered.ChartFourierProof` for transforming pullbacks
applies to the isometries in `ConicIsometry`. If both $f$ and $f\circ g$
have period $L$, the preceding uniform bound puts both contracted Fourier
transforms in the domain of the local scaling identity. Fourier transformation
and dilation commute with pullback by $g$. Thus `levels` gives covariance
of $P_n\circ A$ at level $L$ with the original multiplier. The small
exponentials share one domain and hence one threshold. A triple action
uses its own domain.

For any fixed pair $b=f\circ g,f$ it suffices to contract their two compact
supports separately. If the multiplier is $c$, then $P_n(b-cf)=0$ eventually.
Every functional in the annihilator of `tailKernel` therefore satisfies
the global scaling law. By `fourier_action` its composite with $A$ satisfies
the same law. `symmetries` records both conclusions with the quantifiers
of `InnerActions`.
