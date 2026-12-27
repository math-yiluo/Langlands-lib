# Sections detected by a finite étale group

Let $Y$ be a scheme over an algebraically closed field $k$ and $J$ a
commutative group scheme on $Y$. Suppose the sections of $J$ over
$T\times_k Y$ inject naturally into the $T$-points of a finite étale group
$G$ for every test $T$. This is the [section bound](UnframedPicardModel.md)
used for unframed Picard classes. The motivation is the stabilizer calculation
preceding Lemma 4.8.4 in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
p. 69. The following consequences are formal deductions from the bound.

* `SectionsEmbedInFiniteEtale.finite` shows that the sections over the ground
  field form a finite group. The scheme $G$ is compact and discrete, and a
  rational point is determined by its underlying point.
* `evaluationImage` is the subgroup of $M(k)$ obtained by applying a given
  evaluation homomorphism to these sections, for a group scheme $M$ over
  $k$. For instance $M$ can be the fibre of $J$ at a marked point.
  `finite_evaluationImage` follows from surjectivity onto the image.
* `SectionsEmbedInFiniteEtale.locallyConstant` gives
  `HasLocallyConstantSections Y J`. Thus every family of sections comes
  fppf locally on its test from a section over $k$.

The local constancy argument refines the open neighbourhood construction in
[LocallyConstantSectionsProof](LocallyConstantSectionsProof.md). Each point
of $G$ comes from an open rational section. Around each point of $T$, take a
nonempty affine open $U$ on which the image of the family is constant.
The two pullbacks to $U\times_k U$ have identical images, hence coincide by
injectivity. Pullback along $Y\to\operatorname{Spec} k$ preserves this
fibre product. Since $U\times_k Y\to Y$ is faithfully flat and quasi-compact,
it is an effective epimorphism. The section therefore descends by
`CocycleTorsor.exists_desc`. The opens $U$ cover $T$, giving the required
covering sieve even though the injection need not exhaust $G(k)$.
