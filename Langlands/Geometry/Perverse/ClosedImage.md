# Direct image from a closed subscheme

Let $i:Z\hookrightarrow X$ be a closed immersion with $X$ of finite type
over a field and $\ell$ invertible. In the bounded constructible categories
of `Basic`, `ClosedImageStatement` gives direct image $Ri_*$ with
invertible counit $Li^*Ri_*\to 1$. The predicate `ClosedBounds` says that
$Ri_*$ preserves and reflects both middle bounds at every integer.

For a complex $K$ on $X$, the unit $K\to Ri_*Li^*K$ is invertible if
and only if `closedSupport` of $K$ is contained in $i(Z)$. Thus pullback
recovers the object on $Z$ for a complex supported on this closed set.

This is the derived closed immersion criterion for passing to the support
of a perverse sheaf. It comes from joint detection of isomorphisms on the
open and closed parts, vanishing of closed direct image on the open part,
and the definitions of the two bounds. The statement uses the bounds
themselves and requires no choice of truncations.
