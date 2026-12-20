# The centralizer of a regular toral Lie vector when the Weyl order is a unit: proof

`Langlands.Endoscopy.Weighted.GeometricLie.weylUnitCentralizer` proves
`Langlands.Endoscopy.Weighted.GeometricLie.WeylUnitCentralizerStatement`.

Let $G$ be an affine group scheme over a field $k$ with a split pinning $p$, pinned
maximal torus $i:T\to G$ and root datum with Weyl group $W$. Assume that $|W|$ is a
unit in $k$. Let $\xi$ be a Lie vector of $T$ over $k$ and $x$ a point of the toral
algebra over $k$ such that `IsToralTangent ξ x` holds and the root product
evaluates to a unit. The theorem shows that $i$ represents the full stabilizer
functor `Lie.elementCentralizer G (toralVector p ξ).toMul` on all test schemes over
$\operatorname{Spec} k$, including nonreduced and non-affine ones. No further
hypothesis on the characteristic is used.

Below, a regular toral tangent over a $k$-algebra $A$ is a pair $(\xi,x)$ of a Lie
vector $\xi$ of $T$ over $A$ and a $k$-algebra map $x$ from the toral algebra to $A$
with `IsToralTangent ξ x`, such that $x$ sends the root product
`rootDiscriminant` to a unit.

The argument is the split toral centralizer calculation of Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.4,
pp. 12–13 (Lemma 1.4.3), in the form of `Langlands.Ngo.toralCentralizer_of_weylFree`.
That proof uses `GoodCharacteristic` only to show that a Weyl element fixing a point of
the regular toral locus is trivial. Here that step uses
`GeometricLie.weyl_eq_one_of_fixed` instead, whose only hypothesis is that $|W|$ is a
unit in $k$.

## Constant normalizer points

`normalizingAut_inv_fixes` repeats the private lemma of the same content in
`Langlands.Ngo.ToralStabilizerWeyl`. Let $n$ be a $k$-point of the normalizer of $T$
whose image over a $k$-algebra $A$ fixes the vector $di(\xi)$. Write $\sigma$ for
conjugation by $n$ on $T$. The inverse adjoint action also fixes $di(\xi)$, so
`IsNormalizingPoint.conj_comp` for $n^{-1}$ gives $i(\sigma^{-1}(\xi))=i(\xi)$ at the
dual-number point $\xi$. The closed immersion $i$ is a monomorphism, hence
$\sigma^{-1}(\xi)=\xi$.

`constant_centralizes_of_weylUnit` follows `ToralStabilizer.constant_centralizes`.
Assume $A$ is nonzero, $(\xi,x)$ is a regular toral tangent over $A$ and $n$ is as
above. The image comparison of `Langlands.GroupScheme.weylGroup` gives a Weyl element
$w$ with $w\chi=\chi\circ\sigma^{-1}$ for every character $\chi$. The tangent equation
`IsToralTangent` and $\sigma^{-1}(\xi)=\xi$ give $x(w\chi)=x(\chi)$ on the linear
generators. By `toralAlgHom_ext` this means $x\circ w=x$ on the toral algebra.
`weyl_eq_one_of_fixed` then gives $w=1$, and the kernel comparison of
`Langlands.GroupScheme.weylGroup` shows that $n$ centralizes $T$.

## Affine tests

`mem_range_of_toralVector_fixed` is the calculation over an arbitrary commutative
$k$-algebra $A$. Let $(\xi,x)$ be a regular toral tangent over $A$ and let
$g\in G(A)$ fix $di(\xi)$. The proof combines the following lemmas of
`Langlands.Ngo.ToralStabilizerNormalizer`.

1. `ToralStabilizer.normalizes` places $g$ in the normalizer of $T$.
2. `ToralStabilizer.centralizes_of_fields` reduces centralization of $T$ by $g$ to
   the images of $g$ over fields $K$ under $k$-algebra maps $f:A\to K$.
3. Over such a field, `tangent_map` and `fixed_map` transport the hypotheses along
   $f$. `ToralStabilizer.centralizes_of_constant` then reduces centralization to the
   constant normalizer representatives fixing the vector.
   `constant_centralizes_of_weylUnit` treats these.

So $g$ centralizes $T$ over $A$. The maximal torus centralizer theorem
`maximalTorusCentralizer` puts $g$ in the image of $i$.

## All test schemes

`weylUnitCentralizer` checks the two parts of `SubgroupFunctor.IsRepresentedBy`.
The inclusion $i$ is a monomorphism since it is a closed immersion. The torus is
commutative, so `Lie.range_le_elementCentralizer_target` places the image of $i$ in
the stabilizer of $di(\xi)$ on every test scheme.

For the reverse inclusion, $G$ is smooth, hence locally of finite type, and affine.
`Lie.elementCentralizer_isClosedRepresentable` represents the stabilizer by a
closed subgroup. By `SubgroupFunctor.le_of_closed_isRepresentedBy_of_affine_tests`
it suffices to test points over affine schemes $\operatorname{Spec} B$ over
$\operatorname{Spec} k$. Give $B$ the $k$-algebra structure of the structure map.
`Lie.mem_elementCentralizer_adjoint_iff` turns membership into the adjoint equation
for the image of $di(\xi)$ over $B$. By `lieKernelMap_target` this image is
$di(\xi_B)$, where $\xi_B$ is the base change of $\xi$. The pair $(\xi_B,x_B)$ is again
a regular toral tangent, by `tangent_map` and the image of the unit root product.
`mem_range_of_toralVector_fixed` then places the point in the image of $i$.
