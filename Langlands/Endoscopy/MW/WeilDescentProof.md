# Proof of finite Weil descent

`Langlands.Endoscopy.MW.weilDescent` proves
[`WeilDescentStatement`](WeilDescent.md).

The nonarchimedean argument adapts the extension in
`Langlands.Weil.Representation.FiniteImageExtensionProof` to a finite target
group. Give the image of the given homomorphism $r$ the discrete topology.
The open kernel makes the map into this image continuous at the identity,
hence everywhere.

Write $\varphi$ for the residue degree map on the absolute Galois group.
Choose a geometric Frobenius $w$ of degree one in the Weil group. Apply
`profiniteIntegerLifting` to the integral powers of the projection of $w$
and to the powers of $r(w)$. The resulting continuous homomorphisms $s,t$
from the profinite completion of the integers satisfy
$\varphi\circ s=\operatorname{id}$ by density of the integers. Thus $g s(\varphi(g))^{-1}$ is in inertia,
which embeds canonically into the Weil group. The function
$$
  g \longmapsto r\big(g s(\varphi(g))^{-1}\big)\,t(\varphi(g))
$$
is continuous. For a Weil element $x$ of degree $m$, the inertia term at
its projection comes from $xw^{-m}$, and the last factor equals $r(w^m)$.
Their product is $r(x)$, with the order of the two factors fixed even
when the image is noncommutative. Density of the pairs of projected Weil
elements in the square of the Galois group gives multiplicativity. The resulting Galois
homomorphism has open kernel, so `exists_finiteStage` factors it through
a finite Galois extension. Compose this factorization with the inclusion
of the finite image into the original target.

Every complex unit is an $m$-th power for $m$ the order of the finite
image. Its image is therefore trivial by Lagrange's theorem. This gives
the trivial factorization over the complex field. Over the real field,
the complex units are the kernel of the surjective Weil projection, so
the map descends to the absolute Galois group. This group is finite and
Hausdorff, and `exists_finiteStage` applies again.
