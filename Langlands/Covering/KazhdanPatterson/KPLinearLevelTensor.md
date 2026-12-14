# Smoothing at a finite level as an adelic tensor

For a number field $K$ and $n=r+1$, `kpAmbientLevelTensor` transports
$\psi\otimes 1_U$ to the adelic group of the general linear group scheme.
Here $\psi$ is a smooth compactly supported archimedean kernel and $U$ is
compact open in the finite adelic group. The indicator has value one on
$U$. The tensor is an adelic test by the smooth tensor lemma, and continuity
and compact support give integrability.

`kpAmbientLevelTensor_action` identifies the canonical integrated right
action of this tensor on the full quotient with

$$ c\,R_\infty(\psi) P_U, $$

where $P_U$ is `kpAmbientLevelProjection` and $c$ is nonzero. This is a
product integration identity. With archimedean Haar measure prescribed,
choose finite Haar measure so their product transports to the canonical
adelic Haar measure. On each vector Fubini applies by isometry of the
action and integrability of the tensor. Write each translation as its
infinite translation times its finite translation. Moving the first
through the inner integral leaves the integral of the finite action over
$U$. Subgroup averaging identifies that integral with $P_U$ times the
finite measure of $U$, which is positive and finite by openness and
compactness. This measure, viewed in the complex numbers, gives $c$.

`kpAmbientLevelTensor_traceClass` compresses the equality to the discrete
spectrum and cancels $c$ by stability of trace class under scalar
multiplication. Thus `kpRankTwoFixedLevelTraceClass_of_discrete` derives
the fixed-level assertion in rank two under the hypothesis
`GeneralLinearDiscreteTraceClassStatement`.
