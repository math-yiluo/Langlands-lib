# Normalizing the GL operator in measured Levi coordinates

`Langlands.Endoscopy.Tempered.mixedBlockChart` proves
[`MixedBlockChartStatement`](MixedBlockChartStatement.md). This calculation
connects the signed block action to the character comparison used in
AGIKMS, [Appendix D.2, pp. 181–182](https://arxiv.org/abs/2410.13504v3).
The key point is to identify the operator in the original Levi model before
computing its character in cycle coordinates.

## From a residual occurrence to a unique operator

Write $\pi$ for the GL representation and $\theta$ for the GL part of the
lift. The measured chart $\alpha$ conjugates $\theta$ to a signed permutation
$\delta$ of the matrix blocks. `blockRegrouping` gives a positive period for
this permutation with its twists. Iterating $\alpha\theta=\delta\alpha$ and
using injectivity gives the same period for $\theta$.

Choose one occurrence in the residual packet and let $\rho_{\rm res}$ be its
model. The inducing operator maps the representation pulled back by the
inverse lift to the original one. Evaluating its intertwining law at the
image of $(g,1)$ gives an equivalence
$$
\pi\otimes 1_{V_{\rm res}}\simeq
(\pi\circ\theta)\otimes 1_{V_{\rm res}}
$$
on the GL subgroup. Indeed, conjugation by the residual element fixes the
identity. The residual space is nonzero by irreducibility. The GL tensor is
irreducible by the scalar endomorphism theorem for its admissible irreducible
factors and `FiniteTensor.isIrreducible_external`. Its pullback along the
automorphism is also irreducible. Thus `cancelResidual` can apply
`TensorMultiplicity.nonempty_equiv_of_tensor_trivial` to obtain a forward
extension of $\pi$.

Conjugate this extension by the given representation equivalence $e_0$ to
the matrix model. Each signed arrow preserves the subgroup character by
transport across the dimension equality followed, when required, by the
given twist. With the nonzero forms on the one-dimensional Whittaker lines,
[`blockPermutation`](BlockPermutation.md) now gives a unique extension $A$
fixing their nonzero product $\Lambda$. Transport $A$ back to $U$. Then
$e_0U=Ae_0$ and $\Omega=\Lambda e_0$ is nonzero and fixed. Conjugating any
other extension fixing $\Omega$ gives one fixing $\Lambda$, proving uniqueness.

For the stronger invariance assertion, take a form $\omega$ for a subgroup
realizing every matrix axis with its character. Evaluating on the supplied
lifts of the axis elements shows that $\omega e_0^{-1}$ has the requisite
equivariance on every matrix axis. The invariance conclusion of
`blockPermutation` fixes this form under $A$, so $\omega U=\omega$.

## The signed cycles and their measures

[`signedCycleModels`](SignedCycleModelsProof.md) supplies the decomposition
into cycles, the common width $n_i$ of each cycle, and the chart $\beta$
on matrix blocks. The permutation advances one position. The changes of
coordinates start with zero sign at position zero and leave just the sum of
the signs at the last step of the rotation. In particular the total sign
weighted by block width is preserved. The width at position zero is a block
of the proper Levi, so `gl_smaller` bounds $n_i$ strictly by the ambient
degree.

The chart on the original group is $\gamma=\beta\circ\alpha$. Its rotation
law follows from those of the two charts. Composing their measure identities
gives
$$
\gamma_*\nu=\prod_i\mu'_i,\qquad
\mu'_i=\prod_{k\in\mathrm{Fin}(m_i+1)}\mu_{n_i},
$$
where $\nu$ is the GL Haar measure in the Levi model. To use the model
part of `signedCycleModels`, evaluate the forward intertwining law for
$U$ at $\theta^{-1}g$. This gives the required equivalence
$\pi\circ\theta^{-1}\simeq\pi$ with underlying map $U$. We obtain an
equivalence $b$ to the tensor of cycle models $Y_i$ along $\gamma$.
Each $Y_i$ is the repeated tensor of the transported position-zero
representation. That representative is admissible and irreducible and
admits an extension for the wrap twist.

## Character comparison

The Whittaker space of the representative still has dimension one. Choose
a nonzero generator. For the specified single-block sources,
[`glCycleSource`](GLCycleSourceProof.md) uses the smaller tempered ECR1
hypothesis and the block membership above to give the cycle input.
[`cycleNormalization`](CycleNormalizationProof.md) yields totality of
`CycleMatch` and operators $T_i$ computing its values and fixing every
cycle Whittaker form.

To identify $U$ with the tensor of these operators, lift an element of a
cycle subgroup on its axis through $\beta$. Its original block characters
multiply to the cycle character. Applying the product form to pure tensors
and using $e_0$ therefore gives the cycle axis law for $\Omega$ along
$\gamma$. In `normalizedTensor`, fix all but one entry of a pure tensor
in $\Omega b^{-1}$. The resulting linear form is a Whittaker form on that
cycle by the axis law. Applying $T_i$ in that slot preserves it. Extending
linearly and applying `FiniteTensor.map_induction` over all slots proves
invariance under the tensor operator. Its transport back along $b$ is an
extension fixing $\Omega$, hence equals $U$.

Finally `chartTrace` transports the twisted distribution through $\gamma$
and $b$. On a tensor of cycle tests the external tensor trace formula gives
$$
\Phi\!\left(\gamma^*(\bigotimes_i f_i)\right)
=\prod_i\Theta^{T_i}_{Y_i,\mu'_i}(f_i)=\prod_i z_i
$$
whenever each $f_i$ matches $z_i$. The exact pushforward of Haar measure
accounts for the absence of a measure scalar. Continuity of the rotations
follows coordinatewise from continuity of the wrap twists. This supplies
the source side of `MixedLevi.CycleComparison`. The orbital families,
single transfers, target tensor formula and point-group normalization on
supported matching tests come from the assumed `MixedLevi.CycleTarget` in
these same coordinates.
