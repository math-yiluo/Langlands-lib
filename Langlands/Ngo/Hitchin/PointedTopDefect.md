# Vanishing of the defect on the greatest pointed stratum

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.6.4
(printed p. 101), asserts that for $\deg D>2g$ one has
$\delta(\psi_G)=0$. Here $\psi_G$ is the greatest stratum of §5.3.3.
`PointedTopDefectStatement` uses the geometric normalization defect
`cameralDelta` from the formula in Corollary 4.9.4. The nonempty open `V`
of parameters with smooth cameral curve is the geometric input from §4.7.
Only its rational points need satisfy this smoothness condition over the
algebraically closed ground field.

The base represents sections of the characteristic bundle with its positive
weighted presentation. The mark is fixed on the curve. Given a universal
cameral normalization over the generically regular open, take any radicial
stratification of its pullback to the pointed space. For every greatest
index the statement gives a rational point of that stratum with smooth
cameral fibre. It also asserts vanishing of the defect at the forgetful
image of every point of the stratum, including nonclosed points. Existence
of the greatest index in the irreducible case is a separate consequence of
`FrontierStratificationStatement`.

The base change lemmas here compare the two descriptions of a fibre used
in this argument. `cameralReindex` maps the individual curve to the
family. The pullback square for this map follows by cancelling the square
defining the original cameral cover and pasting with the square for the
change of parameter on the base curve. Transport along the resulting
isomorphism proves `smooth_cameralReindex_iff`.

The route to vanishing is to apply `PointedSmoothLocusStatement` to the
dense open greatest stratum. The comparison above gives a smooth fibre over
the forgetful image. The split curve there is étale over a smooth curve,
so its normalization quotient vanishes. One can use the constancy of
Lemma 5.6.1 with trivial finite groups, keeping the same splitting cover
and lattice. This measures the whole tensor product before taking
invariants. Its dimension is finite by coherence and properness, so
vanishing on the stratum forces every invariant subspace to vanish. This
explains why the assertion needs no hypothesis on the orders of the two
finite groups. It concerns only the zero value of the defect.
