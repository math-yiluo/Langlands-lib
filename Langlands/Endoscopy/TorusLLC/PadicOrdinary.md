# Ordinary correspondence over a p-adic splitting field

Let $F$ be a p-adic field with its canonical topology, and $E/F$ a finite
Galois subextension of the chosen algebraic closure. The quotient $q$ of
$W_F$ onto $\operatorname{Gal}(E/F)$ is the [restriction of the Weil
projection](PadicTate.md). Its kernel is open by continuity of the
projection and openness of the fixing subgroup. `padicKernelEquiv`
identifies the kernel with the Weil subgroup fixing $E$ by the identity
on underlying elements. Both directions are continuous in the subspace
topologies.

`padicKernelMap_quotient` composes this homeomorphism, the [topological
abelianization projection](../../ClassFieldTheory/Local/Galois.md), and
the constructed reciprocity homeomorphism to obtain a quotient map
$\ker q\to E^\times$. For a commutative group scheme $T$ that becomes a
split torus over $E$, the kernel acts trivially on the analytic dual.
Consequently every continuous ordinary cocycle restricts to a homomorphism
there. Each [cocharacter coordinate](FiniteDualCoordinates.md) descends
through the topological abelianization because $\mathbb C^\times$ is
Hausdorff. Injectivity of reciprocity and separation by these coordinates
give `padicKernelMap_trivial`.

For $T$ affine and locally of finite type, `exists_padicOrdinary` gives a
homomorphism from continuous ordinary cocycles to continuous characters of
$T(F)$ satisfying `IsOrdinaryTorusLLC`. Each cocycle matches its character
for the specified section of $q$ and the constructed coefficient map.
This follows from the [finite construction](FiniteOrdinary.md), the
[continuity criterion](FiniteNormTopology.md) with the module topology
on $E$, and the [local Tate class](PadicTate.md).
