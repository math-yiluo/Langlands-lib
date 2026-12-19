# Geometric vanishing by two adjunctions

`Langlands.Geometry.Perverse.weilVanishing` proves `WeilVanishingStatement`.
It implements the fixed-vector argument of BBD, *Faisceaux pervers*,
Proposition 5.1.15(iii), for images of maps from the strict derived Weil
category. It uses two adjunctions to pass from the point calculation to
internal Hom.

Suppose $L\dashv R$, with functors $U,V$ out of the two categories and
a natural isomorphism $VL\simeq PU$, where $P$ preserves zero morphisms.
Given $s:LA\simeq B$ and $f:B\to N$, let $g:A\to RN$ correspond to
$f\circ s$. If $U(g)=0$, naturality implies $V(Lg)=0$. Applying $V$
to the formula $f\circ s=\epsilon_N\circ Lg$ and cancelling the image of
$s$ proves $V(f)=0$.

For the structure map $a:X\to\operatorname{Spec}k$, take
$a^*\dashv Ra_*$ and the geometric forgetful functors. The comparison
is `WeilComplex.upperStarCompForgetIso`, and pullback preserves the
constant complex. By `weilPointSections` in degree zero, a Weil map from
the constant complex on the point to $Ra_*N$ gives a fixed vector in
$H^0(\bar X,N)$. If this vector is zero, the pointed bijection gives
vanishing after forgetting. The adjunction argument gives the first
assertion.

For the second application use the ambient derived categories and the
adjunction between $-\otimes K$ and internal Hom out of $K$. Restrict the
natural tensor comparison in `nativeDerivedClosedComparison` to the
second argument $K$. The geometric tensor functor preserves zero
morphisms since it is a left adjoint. Identify the unit with the constant
complex and the right adjoint at $M$ with the object underlying `weilHom K M`
by `homModels.nativeModel`. The transpose, composed with this isomorphism,
is a morphism in the full subcategory of Weil complexes. Apply the first
assertion and cancel the isomorphism after forgetting. The adjunction
argument now gives the second assertion.

Finally `weilDual_shift` changes the sign of the shift, so the lower
bound on $M[i]$ is $w+i$. Apply `tensorWeights` to $K$ and $M[i]$ in
cohomological degree zero. The strict inequality kills the fixed vectors
and the second assertion finishes the proof.
