# The smooth regular orbit of the Kostant section

`Langlands.Ngo.regularOrbit` proves `Langlands.Ngo.RegularOrbitStatement`.
For a split pinning satisfying `GoodCharacteristic`, take a scheme action
representing the adjoint action, a characteristic map $\chi$ and a Kostant
section $\epsilon$ as in the statement. The restriction of $\chi$ to the
regular open is smooth, and

$$
G\times\mathfrak c\longrightarrow\mathfrak g^{\mathrm{reg}},\qquad
(g,a)\longmapsto\operatorname{Ad}(g)\epsilon(a)
$$

is smooth and surjective.

The geometric assertions come from Ngô Bảo Châu, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.2,
p. 10, especially Lemma 1.2.3, and the use of smooth surjectivity in the
proof of Lemma 2.1.1, pp. 29–30. The proof here uses the principal grading
and a specialization argument to establish the orbit description.

## Smoothness into the Lie scheme

By `principalGrading`, the principal triple acts with the bounded grading
required by `kostant_transverse`. The sum of the orbit and slice tangent
directions spans the Lie algebra at every slice point. `sectionOrbit_tangent`
implements tangent lifting over dual numbers, translating from the identity
to any point of the source. The section makes the toral base a retract of
the Lie scheme. Both are smooth, so the geometric tangent criterion gives
`smooth_sectionOrbit` into the whole Lie scheme.

## Image and descent

`range_sectionOrbit_subset` computes the relative dimension as the rank,
identifies the stabilizer dimension on the section and transports it by
conjugacy. The resulting open image lies in the regular open.

For the converse `lieRegularSet_subset_range_sectionOrbit` takes a
geometric point over any point of the rank locus. The Borel conjugacy
result `exists_adjoint_mem_nonpos` moves the Lie vector into the span of
the nonpositive principal degrees, preserving the stabilizer dimension by
`dim_stab_act`. For such a vector $x$, the line $x+cf$ in the lowering
direction has constant characteristic by contraction. Openness and
dilation put cofinitely many of its points in the section orbit. Thus the
orbit of $x$ is contained in the closure of the orbit of
$\epsilon(\chi(x))$ after base change to the geometric field. The two
stabilizers have the same dimension, so the orbit closures coincide. The
closed complement of the open image then excludes the possibility that
$x$ lies outside the image. This is `KostantDilation.nonpos_image`.
Translation invariance returns to the original geometric point.

The two containments identify the image with the regular open, which
was defined as the interior of the rank locus. `regularOrbit_of_range`
factors the orbit map through the open and descends smoothness of the
second projection along the resulting smooth surjection to prove smoothness
of the restricted characteristic map.
