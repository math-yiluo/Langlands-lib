# Local freeness and dual coordinates of the smooth affine Lie scheme

`Langlands.GroupScheme.Lie.vectorBundle_spec` proves `VectorBundleStatement`
for a smooth affine group scheme $G$ over $\operatorname{Spec} R$, with $R$
any commutative ring. Write $L$ for the additive kernel of reduction
$G(R[\varepsilon]/(\varepsilon^2)) \to G(R)$ and $C$ for the cotangent
module at the identity. The proof derives the vector bundle description
from the dual-number and cotangent constructions in `Lie.VectorScheme`.

## Principal neighborhoods

`Lie.SmoothFiniteProjective` gives finiteness and projectivity of $L$ via
its identification with $C^\vee$. In particular $L$ is finitely presented
and flat. At each prime $\mathfrak p$, `Module.free_of_flat_of_isLocalRing`
gives freeness over $R_{\mathfrak p}$. By finite presentation,
`Module.FinitePresentation.exists_free_localizedModule_powers` then gives
$f \notin \mathfrak p$ such that $L_f$ is free over $R_f$. The rank can
vary between components.

## The canonical algebra equivalence

The function algebra is $\operatorname{Sym}_R C$. The identification
$e\colon C \simeq L^\vee$ given by `dualLieEquiv G` sends $m$ to the
linear form $x \mapsto \operatorname{kernelFunctional}_R(x)(m)$.
Thus `dualGenerator G` sends $\varphi$ to $\iota_C(e^{-1}\varphi)$.
Lifting $e^{-1}$ and $e$ to the symmetric algebras gives inverse maps,
since both composites fix every generator. This proves
`isSymmetricAlgebra_dualGenerator`. Applying `IsSymmetricAlgebra.equiv`
to this result defines `dualSymmetricAlgebraEquiv G`,

$$
\operatorname{Sym}_R(L^\vee) \simeq_R \operatorname{Sym}_R C.
$$

`dualSymmetricAlgebraEquiv_ι` computes its value on $\iota_{L^\vee}(\varphi)$
as `dualGenerator G φ`.

## Evaluation after scalar extension

Let $i\colon R\to A$ be the structure map of a commutative $R$-algebra,
and write $x_A$ for the image of $x\in L$ under `lieKernelMapLinear` along
$i$. Put $k_A=$ `kernelFunctional G A`. To prove $k_A(x_A)=i\circ k_R(x)$,
apply `identityCotangentHomEquiv G A` and compare the resulting derivations
on each coordinate $c$. The right side evaluates $k_R(x)$ on $1\otimes dc$
and applies $i$. This agrees with the left side by
`kernelDerivationEquiv_naturality` and `identityCotangentDualEquiv_symm_apply`.

By `smoothKernelScalarExtension_tmul`, the tensor $a\otimes x$ corresponds
to $a\cdot x_A$. Evaluation is the symmetric algebra lift of the functional
at that vector. Hence `evaluation_dualGenerator_tmul` follows by computing
on $m=e^{-1}(\varphi)$,

$$
k_A(a\cdot x_A)(m)=a\,i(k_R(x)(m))=a\,i(\varphi(x)).
$$
