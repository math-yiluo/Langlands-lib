# The kernel of a change of model on framed torsors

`picardKernel` proves `PicardKernelStatement` by identifying the kernel
on framed torsors with a quotient of finite jet groups.
The geometric argument comes from Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 3.8.1 and the dimension calculation in §3.8,
printed pp. 48–49.

Let $f:G\to H$ be a homomorphism of smooth commutative affine groups over
$R=K[[X]]$ that becomes an isomorphism over $K((X))$, for $K$ algebraically
closed. Fix a Picard law for the framed $G$-torsor classes and a natural map
$p$ of framed classes whose effect on loops is induced by $f$.

By `Jets.exists_positiveQuotient` we have a smooth affine commutative
$K$-group $Q$ and a quotient map from positive $H$-loops, obtained using
finite jets. Smoothness gives local finite type, which together with
affineness gives finite type. The same construction computes
$$
\dim Q = \operatorname{length}_R\bigl(\operatorname{Lie}(H) /
                    df(\operatorname{Lie}(G))\bigr).
$$
It does so by lifting tangent vectors of $Q$ and computing the kernel on
dual numbers. This avoids any smoothness assumption on the kernel of the
map of jet groups.

To apply `PositiveQuotient.kernelPresentation`, `grassmannianInjective`
supplies injectivity of coefficient change along injective maps for both
models. The required flatness and local finite presentation follow from
smoothness. By `localRepresentative`, each framed $G$-torsor class has a
loop representative after a faithfully flat coefficient extension. Finally,
`loopClassDescent` supplies effective descent over Noetherian
coefficient rings for the class obtained by lifting the universal point
of $Q$ locally. As explained in `KernelDescent`, evaluating this descended
class gives natural injective homomorphisms on all affine tests. Their
image consists exactly of those classes sent to the trivial framed class
by $p$. Both the group law and $p$ are used through their formulas on
loops, so the construction works for every choice in the statement.
