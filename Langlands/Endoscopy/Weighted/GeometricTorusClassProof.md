# Inversion of the local torus class

`Langlands.Endoscopy.Weighted.geometricTorusClass` proves
[`GeometricTorusClassStatement`](GeometricTorusClass.md) using the arithmetic
valuation formula [`ArithmeticComparison.arithmeticTorusClass`](ArithmeticTorusAssembly.md).
The proof uses the freedom in `IsFrobeniusComparison` to change the cochain
trivializing inertia. This removes the Galois translate before taking components.

Let $g$ lift geometric Frobenius. Its inverse lifts arithmetic Frobenius
because the absolute residue map is a homomorphism. For a locally constant
cocycle $z$ representing $y$, the arithmetic statement supplies $b$ such
that the cocycle
$$
 t(k)=b^{-1}z(k)k(b)
$$
is trivial on inertia $I$. Each $t(k)$ is fixed by $I$. Indeed, for $i\in I$,
normality gives $k^{-1}ik\in I$, so
$$
 i(t(k))=t(ik)=t(k(k^{-1}ik))=t(k).
$$

Put $a=t(g^{-1})$. Since $a$ is inertia-fixed, $ba$ also trivializes $z$
on inertia. The cocycle law gives $t(g)g(a)=t(1)=1$, hence
$$
 (ba)^{-1}z(g)g(ba)=a^{-1}t(g)g(a)=a^{-1}.
$$
The lemma `inverse_frobenius_value` applies the geometric comparison with
$ba$ and moves inversion through the homomorphisms. Thus $e(y)$ has
underlying twist $[\varphi(j(a))]^{-1}$.

Apply the arithmetic valuation formula with the original $b$. It supplies
an unramified point $a_0$ mapping to $a$ and a cocharacter $x$ representing
its Kottwitz image, with $[x]_\Gamma$ the image of $d(y)$ in full
coinvariants. By `IsKottwitzComponentMap`, the component of $\varphi(j(a))$
is $[x]_I$. The projection formula for $c$ then gives
$c([\varphi(j(a))])=[x]_\Gamma$. As $c_t$ is the restriction of $c$ to
torsion, injectivity of the torsion inclusion yields $c_t(e(y))=d(y)^{-1}$.
Finally `torsionRestriction` is multiplicative in both arguments, so
$\kappa$ evaluated on this inverse equals $\kappa^{-1}$ evaluated on $d(y)$.
