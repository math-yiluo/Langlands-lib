# The centralizer of a stable nonsplit real binary parameter

This is an internal calculation in the matrix model of `EvenOrthogonal` for the full and special centralizers and their quotients in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). The nontrivial discriminant character $\chi$ of $W_{\mathbb R}$ satisfies $\chi(j)=-1$. The dual special group in dimension two is a complex torus on which the nonidentity component acts by inversion. We work with homomorphic Weil sections. The calculations require no continuity or boundedness assumptions.

## The centralizer statement

Suppose that a special isometry $h$ conjugates a Weil section $\phi$ in the L-group to the canonical section $w\mapsto (1,w)$. `CompactBinaryCentralizerStatement` asserts that for each such $h$ there is an isomorphism
$$
e:\{\pm1\}^2\longrightarrow \operatorname{Cent}(\phi^{\mathrm{std}},\mathrm O_2(\mathbb C))
$$
for which $h e(a,b) h^{-1}=a\,c(b)$ as linear operators and the component of $e(a,b)$ is $b$. Here $c(1)$ is the identity and $c(-1)$ negates the second of the two coordinates for the form $2(x^2-y^2)$. The formula arises because the normalized image contains this reflection and consists of the identity and the reflection. Any isometry commuting with the reflection preserves its two nondegenerate lines and acts by a sign on each.

## Results proved in the module

`CompactBinary.inversion`, `commute` and `dual_square` use the split binary chart over the complex numbers. On the complex subgroup of the Weil group the discriminant character is trivial by existence of square roots. Hence the dual part of a section restricts to a character there. `stable_iff` proves that stability is equivalent to triviality of this character. Indeed, the intertwining relation and commutativity force its values to agree with their inverses. Evaluating at square roots then gives triviality. Conversely the dual coordinate at $j$ itself intertwines, since every Weil element is $z$ or $zj$ and $j$ acts by inversion.

`normalize` takes a square root of the inverse dual coordinate at $j$ to construct $h$ for every stable section. Applying the standard representation in `canonical` yields $h\phi^{\mathrm{std}}(w)=c(\chi(w))h$. Even without stability, `centralizer_iff` computes membership in the special centralizer as $x^2=1$. It applies `orthogonalSection` to translate commutation into a fixed point condition and tests it at $j$.

`CompactBinary.family` has two distinct one-dimensional occurrences, corresponding to $1$ and $\chi$. Its determinant parity is the sum of the two coordinates. A vector in the kernel is a multiple of the diagonal vector, which vanishes in the quotient by the center. `component_bijective` combines this injectivity with `evenComparison` for surjectivity. `connected_label` identifies the connected packet group with the resulting trivial kernel. These computations use the dimensions shared with `binaryFamily` while retaining the distinct isomorphism classes.

`projection` transports the component sign of the actual centralizer into the full occurrence quotient by the inverse determinant identification. Assuming the centralizer statement, `CompactBinaryCentralizerStatement.quotient` proves for every stable section that this map is onto and its kernel consists exactly of the scalar signs. The projection of $e(1,b)$ supplies each sign, and the formula for $e(a,1)$ identifies the kernel in the original basis by linearity and injectivity of $h$.
