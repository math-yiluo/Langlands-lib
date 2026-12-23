# Rational points of a quotient by a simply connected kernel over a local field

`Langlands.GroupScheme.affinePointsTarget_surjective_of_simplyConnected_kernel`
proves the following. Let $k$ be a nonarchimedean local field, and let
$q : G \to Q$ be a homomorphism of group schemes over $k$ whose total spaces are
affine. Suppose that $q$ is smooth and surjective as a morphism of schemes and
that its kernel `GroupScheme.kernel q` is simply connected
(`GroupScheme.IsSimplyConnected`). Then the induced map on rational points
$G(k) \to Q(k)$ (`G.affinePointsTarget q (CommAlgCat.of k k)`) is surjective.

This is the usual consequence of the exact sequence
$G(k) \to Q(k) \to H^1(k, \ker q)$ together with Kneser's vanishing of
$H^1(k, \ker q)$ for a simply connected group over a nonarchimedean local field.
The Lean proof carries out the connecting map by hand on a finite Galois
extension instead of using a general exact sequence.

## Lifting a rational point

`LocalQuotientSurjectivity.exists_galois_lift` shows that every $y \in Q(k)$
lifts, after extending scalars to some finite Galois extension $E/k$, to a point
$g \in G(E)$ with $q(g) = y$ in $Q(E)$. The fibre of $q$ over $y$ is a smooth,
surjective, hence nonempty, scheme over $k$, so it has a point over a finite
separable extension $M/k$
(`Langlands.AlgebraicGeometry.exists_finiteSeparable_point_of_smooth`). This
extension embeds into a finite Galois extension $E/k$
(`exists_finite_galois_algHom`), and the composite gives $g$. The identification
of the two base points uses `LocalQuotientSurjectivity.cover_self_ext`: there is
only one morphism over $\operatorname{Spec} k$ into the trivial cover
$\operatorname{Spec} k \to \operatorname{Spec} k$, because its structure map is
an isomorphism.

## The connecting cocycle

For $\sigma \in \operatorname{Gal}(E/k)$ write $\sigma(x)$ for
`GaloisPoint.conjugate k E _ σ x`. Since $q$ commutes with the Galois action
(`LocalQuotientSurjectivity.affinePointsTarget_conjugate`) and $y$ is
Galois-fixed (`GaloisPoint.conjugate_extend`), each
$g\,\sigma(g)^{-1}$ is killed by $q$. Through `kernelPointsEquiv` it comes from a
unique $c_\sigma \in (\ker q)(E)$. The inclusion of the kernel is a
monomorphism, so the cocycle identity
$c_{\sigma\tau} = c_\sigma\,\sigma(c_\tau)$ can be checked after applying it,
where it is a computation in the group $G(E)$ using
`GaloisPoint.conjugate_mul`.

## Vanishing and descent

`GaloisCocycle.ofValues` turns $c$ into a cocycle on the cover
$\operatorname{Spec} E \to \operatorname{Spec} k$, with values
`GaloisCocycle.value_ofValues`. The kernel is affine over $k$ because it is
reductive. By `localSimplyConnectedCocycleVanishing` that cocycle is trivial,
and `GaloisCocycle.isTrivial_iff` produces $f \in (\ker q)(E)$ with
$c_\sigma = f\,\sigma(f)^{-1}$ for all $\sigma$. Writing $f$ also for its image
in $G(E)$, the point $h = f^{-1} g$ satisfies $\sigma(h) = h$ for all $\sigma$.
By `GaloisPoint.mem_range_extend_iff`, which uses that $G$ is affine, $h$ is the
extension of some $x \in G(k)$. Finally $q(x)$ and $y$ have the same extension
to $E$, namely $q(h) = q(f)^{-1} q(g) = y$
(`LocalQuotientSurjectivity.affinePointsTarget_extend`), and extension of
scalars is injective on points of the affine scheme $Q$
(`GaloisPoint.extend_injective`). Hence $q(x) = y$.
