# Almost every point of the rational Lie algebra is regular

Module `Langlands.Endoscopy.LieKernel.RegularAe`, namespace
`Langlands.Endoscopy.LieKernel.RegularGeneric`.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a connected reductive
group over $F$, with rational Lie algebra $\mathfrak g$ (`Space G`). The predicate `Regular G x`
says that $x$ has nonzero `lieDiscriminant` and that its group centralizer
`Lie.elementCentralizer G x` is represented by a maximal $F$-torus. The module proves that this
holds almost everywhere for every additive Haar measure on $\mathfrak g$, the conull clause of
`RegularLocusStatement` on the Lie algebra. The Haar-null conclusion comes from the polynomial
argument of `Langlands.Endoscopy.LieKernel.RegularGeneric` and
`Langlands.Analysis.Local.HaarPolynomialZeroSet`, starting from Harish-Chandra's coefficient
criterion for regularity (*Harmonic Analysis on Reductive p-adic Groups*, Lecture Notes in Math.
162, 1970, Part VI §1, p. 63). A. Borel, *Linear Algebraic Groups*, 2nd ed., §IV.12, proves the
group analogue, that the regular elements of $G$ contain a dense open set. The module combines `Langlands.Endoscopy.LieKernel.RegularGeneric`,
`Langlands.Endoscopy.LieKernel.RegularGenericCentralizer` and the results on regular points of
the Lie algebra of a rational maximal torus in `Langlands.Endoscopy.LieKernel.RegularCartan` and
`Langlands.Endoscopy.LieKernel.RegularCartanConull`.

## No root vanishes when the tangent centralizer is toral

`rootValue_ne_zero_of_elementCentralizerLie`: let $K$ be a separable closure of $F$,
$t : S \to G$ a rational maximal torus (with $S$ affine) and $v \in \operatorname{Lie} S(F)$.
Suppose that the tangent centralizer `elementCentralizerLie G (dt v)` is contained in the image of
$dt$. Then every root of the Galois pinning `RegularCartan.pinning K hG t ht` (the root datum of
$(G_K, S_K)$) has nonzero differential at $v$, in the form used by
`RegularCartan.centralizer_eq`: the dual-number part of the root's value at the image of $v$ in
$\operatorname{Lie} S_K(K)$ is nonzero.

*Proof.* Suppose the root $\alpha_i$ has value $0$ at $v$. The root is a nonzero character
(`roots` consists of nonzero characters, and the root datum's roots are the roots of
$t_K$). It has a nonzero root vector $w$ (`RegularCartan.exists_rootVector`). Then
$[\iota(1 \otimes dt(v)), w] = d\alpha_i(v)\, w = 0$ (`RegularCartan.scalarExtension_bracket`),
with $\iota$ the scalar extension isomorphism $K \otimes_F \mathfrak g \cong
\operatorname{Lie} G_K(K)$. Since $S_K$ is split, the hypothesis on the tangent centralizer and
`RegularGenericCentralizer.eq_zero_of_mem_weightSpace_of_lie_eq_zero` give $w = 0$, a
contradiction.

## The conull clause

`ae_regular`: for every additive Haar measure $dX$ on $\mathfrak g$, almost every $x$ satisfies
`Regular G x`.

*Proof.* By `RegularGeneric.ae_exists_maximalTorus`, almost every $x$ has nonzero
`lieDiscriminant` and lies in the image of $dj$ for a maximal $F$-torus $j : T \to G$ whose image
of $\operatorname{Lie} T(F)$ is the whole tangent centralizer of $x$. Write $x = dj(u)$. The
previous section, applied with $K$ the separable closure `SeparableClosure F`, shows that no root
vanishes on $u$. Then `RegularCartan.centralizer_eq` shows that $j$ represents the group
centralizer of $x$.
