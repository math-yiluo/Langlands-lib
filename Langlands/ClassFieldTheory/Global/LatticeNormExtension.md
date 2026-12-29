# Extension from a sublattice modulo norms

Let $E/F$ be a finite Galois extension of number fields, $G$ its group and
$C_E$ the idèle classes of $E$. Let $i:X\hookrightarrow Y$ be an equivariant
injection of finite free integral lattices. Write $A,B$ for their actions.
For a homomorphism $v:X\to C_E$, `latticeClassNorm` is the product
$$
 (N v)(x)=\prod_{g\in G} g\big(v(A(g^{-1})x)\big).
$$
The action on values is the arithmetic action `relativeIdeleClassAut`.

`LatticeNormExtensionStatement` concerns an equivariant homomorphism
$p:X\to C_E$. Suppose that for every $b:G\to Y$ with $b(1)=0$ and every
$d:G\times G\to X$ with
$$
 i(d(g,h)) = b(g)+ B(g)b(h)-b(gh),
$$
the function $p(d(g,h))$ is of the form $a(g)\,g(a(h))/a(gh)$ for some
$a:G\to C_E$. Then there exist an equivariant homomorphism $f:Y\to C_E$
and an arbitrary homomorphism $v:X\to C_E$ such that
$p(x)=f(i(x))\,(N v)(x)$. The index of $i(X)$ in $Y$ is unrestricted.

## Origin of the criterion

This is a derived formulation of the degree-zero lattice duality consequence
of Tate–Nakayama. The anticipated pairing evaluates an invariant map
$X\to C_E$ on a two-cocycle in $X$, then applies the relative invariant in
$\mathbb Q/\mathbb Z$. It should identify the invariant maps modulo norms
with the dual of $H^2(G,X)$. Indeed, the degree shift by the fundamental
class relates that norm quotient to $H_1(G,X^\vee)$, whose dual identifies
with $H^2(G,X)$ via the rational coefficient sequence.

With this perfect evaluation pairing, the criterion follows by dualizing
$H^2(G,X)\to H^2(G,Y)$. Its kernel consists exactly of the classes tested
above. A normalized representative mapping to a coboundary admits a
primitive $b$ with $b(1)=0$ by evaluation at $(1,1)$. A character killing
the kernel factors through the image and extends to $H^2(G,Y)$ by
divisibility of $\mathbb Q/\mathbb Z$. Its representing map $f$ then
agrees with $p$ on $X$ modulo norms. This explains the formulation. The
module states the criterion and does not prove the pairing or the criterion.
