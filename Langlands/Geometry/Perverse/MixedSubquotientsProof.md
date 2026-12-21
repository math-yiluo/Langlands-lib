# Mixed subquotients by localization

`mixedSubquotients` proves [MixedSubquotientsStatement](MixedSubquotients.md)
in the middle perverse heart on a separated scheme $X$ of finite type over
a finite field $k$. We take $\ell$ prime and invertible in $k$ and use
mixedness for a fixed complex embedding of the coefficient field. The
proof uses induction on closed subsets as in Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, §§5.1.3–4 and 5.1.7(ii), pp. 124–126.
Here the octahedral axiom and perverse cohomology produce the quotient
supported on the boundary.

Given an epimorphism $B\to C$ in the heart with $B$ mixed, write $A$
for its kernel. By [heart_shortExact_iff](GenericRankProof.md) the short
exact sequence gives a distinguished triangle
$A\to B\to C\to A[1]$.

## A quotient with closed support

Suppose $C$ is supported on a closed subscheme $i:Z\to X$ for which
the quotient assertion holds. By [closedImage](ClosedImageProof.md) the
unit $C\to Ri_*i^*C$ is invertible, and $Ri_*$ reflects both perverse
bounds. Thus $i^*C$ is perverse. Since $i^*A$ is perversely bounded
above by zero, perverse cohomology of the pulled back triangle gives an
epimorphism
$$
 {}^pH^0 i^*B\longrightarrow {}^pH^0 i^*C\simeq i^*C.
$$
The source is mixed by [pullback](ArithmeticMixedProof.md) and
[perverse truncation](MixedTruncationProof.md). Applying the assertion
on $Z$ proves mixedness of $i^*C$ and hence of $C$ by direct image.
This is `supportedQuotient`. In particular, the reduction of $X$ has
image all of $X$, so the reduced case suffices at each induction step.
The empty case follows from vanishing of all stalks.

## Restricting to a smooth open

On a nonempty reduced scheme choose a nonempty smooth irreducible open
$j:U\to X$ of dimension $d$ where $j^*A$ has lisse cohomology. The
lisse support bound gives $j^*A\in D^{\le -d}$ in ordinary degrees.
The perverse lower bound on $j^*C$ gives $j^*C\in D^{\ge -d}$.
Apply `mixed_third_of_ordinary_bounds` to the restricted triangle.
Even in the common degree $-d$, the map $H^{-d}j^*A\to H^{-d}j^*B$
is monic since $H^{-d-1}j^*C=0$. The degreewise weight estimate gives
mixedness of $j^*A$, hence also of $j^*C$.

## Recovering the kernel and quotient

Put $R=Rj_*j^*C$. Let $E$ and $D$ be the fibres of the unit $C\to R$
and of the composite $B\to C\to R$, respectively. Direct image gives
mixedness of $R$, so $D$ is mixed. Both $C$ and $R$ have perverse lower
bound zero. The rotated triangle $R[-1]\to E\to C\to R$ gives the same
bound for $E$. The unit becomes invertible after applying $j^*$ because
the counit is invertible. Thus $j^*E=0$.

The octahedral axiom gives a triangle $A\to D\to E\to A[1]$.
Since ${}^pH^{-1}E=0$ and ${}^pH^1 A=0$, its perverse cohomology gives
a short exact sequence
$$
 0\longrightarrow A\longrightarrow {}^pH^0D\longrightarrow
 {}^pH^0E\longrightarrow 0.
$$
The middle term is mixed. Open restriction commutes with both perverse
truncations, so `zeroOnOpen` gives $j^*({}^pH^0E)=0$. The quotient is
therefore supported on the closed complement. This complement is
strictly smaller, so `supportedQuotient` applies by induction. The short
exact sequence now gives mixedness of $A$, then the original triangle
gives mixedness of $C$. Finally, for any monomorphism into a mixed object,
apply the quotient result to its cokernel and use the associated triangle
to recover mixedness of the subobject.
