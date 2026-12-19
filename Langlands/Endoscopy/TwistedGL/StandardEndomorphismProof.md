# Scalar endomorphisms of standard modules for the general linear group

`Langlands.Endoscopy.TwistedGL.standardEndomorphism` proves
[`StandardEndomorphismStatement`](StandardEndomorphism.md). Let \(F\) be a
p-adic field, \(N>0\), and \(\pi_i\) irreducible tempered representations of
the block groups of \(\mathrm{GL}_N(F)\). For complex parameters \(s_i\) with
weakly decreasing real parts, put
\[
 I=\pi_1 |\det|^{s_1}\times\cdots\times\pi_r |\det|^{s_r}
\]
using normalized induction. Each equivariant endomorphism of \(I\) acts by
a unique complex scalar. The argument allows reducible \(I\).

This is the p-adic scalar assertion of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemma 3.1.1 on p. 64, used in the proof of
Lemma 3.4.1(3) on p. 70. The proof follows their argument via the Langlands
quotient. It establishes the needed multiplicity property by counting
constituents of opposite Jacquet modules.

## Detecting an endomorphism on the head

Write \(q:I\twoheadrightarrow L\) for the canonical projection to the head.
Suppose \(I\) is nonzero of finite length, \(L\) is irreducible and admissible,
and all irreducible quotient maps have the same kernel. For an endomorphism
\(f\), either \(qf=0\) or \(qf\) is surjective. In the latter case
`headEquivOfSurjective` identifies the map with an automorphism of \(L\)
composed with \(q\), since \(\ker(qf)=\ker q\). Admissible Schur's lemma
therefore gives \(qf=a q\) for some \(a\in\mathbb C\), with \(a=0\) in the
first case (`scalar_on_head`).

Assume also that no irreducible quotient of \(I\) is a subquotient of
\(\ker q\). The image of \(f-a\,\mathrm{id}\) lies in \(\ker q\) and has
finite length as a quotient of \(I\). If nonzero, it has an irreducible
quotient \(P\). The image inclusion and this quotient map exhibit \(P\) as
a subquotient of \(\ker q\), while the composite from \(I\) exhibits \(P\)
as a quotient of \(I\). This contradiction proves vanishing
(`eq_zero_of_comp_eq_zero`). Evaluating at any nonzero vector proves
uniqueness of \(a\) (`scalar_of_head`).

## The count for strictly decreasing real exponents

`scalar_standardModule` takes a `TemperedLanglandsDatum` with strictly
decreasing real exponents. As in `TemperedOppositeImage.isIrreducible_image`,
the tensor product of its untwisted blocks is irreducible by admissible
Schur's lemma and `FiniteTensor.isIrreducible_external`, and tempered on the
Levi by `glBlockTensorTempered`. Apply `glTemperedJointSupport` and
`glRelativeRegularComparison`. The comparison supplies the irreducible
head with its common kernel, a refinement, a test representation \(\tau\)
of the refined Levi and an integer \(m>0\). The multiplicity of \(\tau\) is
\(m\) both in the inner opposite Jacquet module of the twisted Levi tensor
and in the composed opposite Jacquet module of its induction \(I\).
`twistedTensor_eq` identifies the Levi twist with the tensor of twisted
blocks. The head is admissible by `CuspidalSupport.cuspidalEmbedding`,
and the standard module is nonzero and of finite length by
`RegularHeadExistence.standardModule_nontrivial` and finite-length
preservation for normalized products.

Let \(J\) be the opposite Jacquet functor for the flattened refinement.
Pull \(\tau\) back along the corresponding Levi equivalence. By
`A6ii.count_flattened` its multiplicity in \(J(I)\) is \(m\). By
`A6ii.quotient_count_ge` the multiplicities in \(J(L)\) and in \(J(P)\)
for every irreducible quotient \(P\) of \(I\) are at least \(m\). Hence
\(\ker J(q)\) has count zero by additivity. If \(P\) were a subquotient of
\(\ker q\), preservation of injections and surjections by \(J\) would force
the count in \(J(P)\) to be zero. `HeadDetectingCount.false_of_kernel_count`
implements this contradiction, giving the exclusion needed above.

## Complex parameters and ties

`exists_standardModule_iso` applies `temperedBlockExhaustion` to each
\(\pi_i\), expressing it as a normalized product of irreducible unitarizable
square-integrable blocks. `realPowerTwist_zero` puts the inner products
at parameter zero. By `refinementSourceEquiv`, the original induction is
isomorphic to the induction of the consecutive list of these blocks, with
\(s_i\) repeated throughout the refinement of block \(i\).
`BlockShape.flattenOuter_mono` preserves the weak order of the real parts.

`QuotientImage.squareIntegrableDatum` takes the real part as exponent,
leaving the imaginary twist on the unitary square-integrable factor.
`squareIntegrableEqualExponentGrouping` combines consecutive factors with
equal exponent into tempered blocks and supplies an isomorphism to the
strict standard module. Conjugation by this isomorphism transports the
endomorphism to the strict case and preserves scalar multiplication in
both directions, proving existence and uniqueness on \(I\).
