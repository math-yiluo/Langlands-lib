# Pointwise comparisons of Fourier kernels

The module defines the two comparison predicates on specified Lie algebra kernels. Each is an equality at regular semisimple elements. Neither predicate quantifies over transfers of tests. The ordinary predicate retains the image relation and the transfer factor. In the nonstandard predicate the relation between geometric classes comes from the rational map of cocharacter spaces.

## Tests and measures

Use `Weighted.RationalLie.Space G`, the rational dual-number tangent space of an affine group of locally finite type. The scope `LieKernel.Instances` selects its module topology and Borel sets, the rational point topology of the group and the Borel structure of the left quotient. `Regular G x` is `RationalLie.RegularTorus x`. It requires a maximal torus representing the full Lie element centralizer and a nonzero determinant on the quotient by the kernel of $\operatorname{ad}x$.

For a nontrivial continuous unitary additive character $\psi$ of the nonarchimedean local field $F$, `Kernel G ψ` contains the following data.

* `pairing` is a symmetric nondegenerate $F$-bilinear form $B$ invariant under $G(F)$.
* `dg` is any Haar measure on $G(F)$. At each regular $x$, `measures` gives a `SimultaneousTransfer.OrbitMeasure` with Haar measure $dt_x$ on the stabilizer $T_x(F)$ and compatible measure $dq_x$ on $T_x(F)\backslash G(F)$. Compatibility includes the Weil integration formula for $dg$.
* `iHat` is a function of two rational Lie elements with values in $\mathbb C$. This field supplies the coefficients to be compared. The analytic characterization of the coefficients, including local constancy and representation of the Fourier orbital integral, is a separate condition.

Write $\delta_G(x)=|\det(\operatorname{ad}x\mid\mathfrak g/\mathfrak g_x)|_F^{1/2}$ with the residue-normalized absolute value. For a Schwartz–Bruhat test, `Kernel.J` is zero off the regular locus and on it is
\[
 J_G(x,f)=\delta_G(x)\int_{T_x(F)\backslash G(F)}f(\operatorname{Ad}(g^{-1})x)\,dq_x(g).
\]
`Kernel.dx` is the self-dual additive measure for $\psi\circ B$. `Kernel.hat` uses the self-dual bicharacter of `UnitConjugation.pairingCharacter` and the same `bicharacterFourierSB` construction as `pairingFourierSB`. Its value at $y$ is
\[
 \widehat f(y)=\int_{\mathfrak g(F)}\psi(B(y,x)) f(x)\,dx.
\]
Symmetry permits the argument order on p. 154 of Waldspurger (1997). `Kernel.gamma` uses `Theta.weilIndex` for $v\mapsto\psi(B(v,v)/2)$. The division by two belongs to the quadratic phase. The Cartan Lie measures in the kernel expansion are self-dual for the restricted pairing, independently of the group measures $dt_x$.

## Ordinary comparison

`OrdinaryData G H` takes a set of rows, an image relation and a complex factor $\Delta$ whose nonzero locus is exactly that relation. For the endoscopic application one must identify these with $\mathfrak h_{G^*\text{-reg}}(F)$, the image relation in §2.2 and the single normalization of the factor in §2.3 without $\Delta_{\rm IV}$. This requires independent geometric input, including the endoscopic datum, connected reductivity, compatible forms and the transport of the torus measures of §2.5. The data type alone does not express that identification.

Fix an algebraic closure $K/F$. `stable` uses conjugacy of the two tangent vectors after extension to $K$. An `Orbits` family meets every rational orbit of the indicated set exactly once, with indices `Fin n`. `OrdinaryComparison K D P Q` requires that `OrdinaryReps` exist for each row $y$ and each regular $z\in\mathfrak g(F)$ and that `OrdinaryAt` hold for all choices. Its formula is
\[
 \gamma_G\sum_x\Delta(y,x)\widehat i^G(x,z)
 =\gamma_H\sum_{y'}\sum_{z'} w(z')^{-1}\Delta(z',z)\widehat i^H(y',z').
\]
Here $x$ runs through the image fibre of $y$ on the $G$ side, $y'$ through the stable class of $y$, and $z'$ through the entire reverse image fibre of $z$ on the $H$ side. All three sums are modulo rational conjugacy. The first and third omit only zero coefficients and may be empty. The third keeps all the relevant stable classes. For each $z'$, `classes` separately presents its full stable class, so $w(z')$ counts its rational orbits. The inverse multiplicity occurs only in the second sum. This implements Waldspurger (1997), pp. 154–155, including the weights on p. 155.

## Nonstandard comparison

Use `Nonstandard.LeviTriple A B` over the fields of [nonstandard transfer](../Nonstandard/TripleTransfer.md). This allows the underlying data of a simply connected `Triple` or the induced data on a Levi. The intended application uses invariant forms identified on corresponding Cartan Lie algebras by $j$ and torus measures matched via the exponential as in Waldspurger (2006), §3.10. These conditions on the supplied kernels are separate from the equation.

For each regular geometric toral parameter $X$ with nonempty rational loci on both sides, `NonstandardComparison T P Q` requires finite rational orbit presentations on both sides. Given any such presentations $(x_i)$ for $X$ and $(y_j)$ for $jX$, `NonstandardAt` requires
\[
 \gamma_A\sum_i\widehat i^A(x_i,z)
 =\gamma_B\sum_j\widehat i^B(y_j,w)
\]
for **every** pair $z,w$ with `T.Corresponds z w`. The second pair can vary independently of the first. `ofFamily` uses the actual points and representative proofs of `Nonstandard.StableFamily`, forgetting its measures. The measures in each kernel remain fixed. Applying this to orbital sums for other compatible choices needs a measure-change argument.

This is a derived comparison target. Section 1.7 of the 2006 manuscript states a matching condition on unnormalized stable integrals. To see the normalization in the target, the two root evaluations on corresponding regular toral parameters differ by the fixed factors $b_i$ of `LeviTriple.roots`. In the root product for the determinant the ratio $\delta_B(jX)/\delta_A(X)$ is therefore $|\prod_i b_i|_F^{1/2}$, independent of $X$. Expressing a raw sum by the normalized sum contributes the inverse discriminant factor at the first argument. Substituting the normalized sum in the Weyl expansion contributes the direct factor at the second argument. The two ratios cancel. The isometry on Cartan Lie algebras transports the self-dual measures. The pointwise version asks for both orientations simultaneously. For fixed stable classes, requiring the left side for each $z$ to equal the average of the right side over $w$, and the converse for each $w$, forces both sides to be constant and equal. This explains the absence of an inverse multiplicity in this pointwise formulation. The module defines the identity and does not deduce it from a matching condition.

## Sources

* J.-L. Waldspurger, *Le lemme fondamental implique le transfert*, `waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`, §§1.1–1.2, pp. 153–155, §2.5, p. 162 and §3.1, pp. 162–163.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript of 15 May 2006, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`, §1.7, pp. 13–15 and §3.10, p. 39. The good-place hypotheses of §4.10, p. 52 do not enter this definition.
