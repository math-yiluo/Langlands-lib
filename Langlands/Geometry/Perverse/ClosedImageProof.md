# Proof of the closed direct image criterion

`closedImage` proves `ClosedImageStatement` for a closed immersion
$i:Z\hookrightarrow X$ with $X$ of finite type over a field and $\ell$
invertible. By `pushStable_of_separated`, the direct image preserves
bounded constructible complexes. Its adjunction counit $i^*Ri_*\to 1$
is invertible by `isIso_pullPush_counit`, giving full faithfulness.

First test the middle upper bound for $Ri_*K$ on the open complement
and on the closed subscheme. The open restriction vanishes by disjointness.
On the closed subscheme the counit identifies the restriction with $K$.
Conversely pullback preserves the upper bound. The lower bound is preserved
by `ge_push`, and it is reflected because a map into $K$ from an upper
bound test object in degrees at most $n-1$ becomes a map from such a test
object on $X$ when testing the lower bound at $n$.
Full faithfulness then gives uniqueness of the map, so it vanishes.

For a bounded constructible complex $A$ on the ambient scheme, containment
of its closed support in $i(Z)$ is equivalent to vanishing on the open
complement, by `nonzeroLocus_meets_iff` and closedness of the image.
In this case the adjunction unit at $A$ restricts to a map between zero
objects on the open. On $Z$ the triangle identity identifies the pullback
of the unit with the inverse of the counit. Joint conservativity of the
two restrictions gives invertibility on the whole scheme. Conversely if
the unit is invertible then the open restriction of $A$ vanishes because
this holds for every direct image from $Z$.
