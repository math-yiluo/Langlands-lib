# Cocharacter weights in a descended grading

`InvariantWeights.comparison` gives the two tests on a graded vector once the
geometric image of a rational cocharacter is known. Its hypotheses identify
that image with a cocharacter of the pinned torus followed by the inclusion,
and identify the given integral direction with the resulting pairings on
characters. The tests concern weight two and the sum of weights at least three.
The proof derives both from the split chart and the Lie algebra identification
in `Residual.Grading.Descends`.

`SplitChart.adjoint_point_expand` computes the action of a torus point in the
chart. It fixes the toral summand and scales each root coordinate by the value
of its character. For a vector of weight $n$, `SplitChart.weight_support`
compares this formula with multiplication by $u^n$ along the cocharacter for
all units $u$ of the algebraic closure. Distinct integral powers give distinct
functions there. Thus the toral coordinate vanishes unless $n=0$, and a root
coordinate vanishes unless its pairing is $n$.

The map `InvariantWeights.coordinates` extends a rational tangent vector,
transports it by the geometric isomorphism, and takes inverse chart coordinates.
This additive map is injective by injectivity of field extension and the
isomorphisms involved. The Lie algebra compatibility makes the coordinates of
a graded vector exactly its prescribed residues. Extension and transport take
rational weight vectors into the corresponding geometric weight spaces.

For the converse, `InvariantWeights.mem_iff` uses the rational weight space
decomposition for a cocharacter. Split a vector into a sum from the specified
weights and one from the complementary weights. The support restrictions for
these two parts are disjoint. If the original vector is supported on the
specified weights, every coordinate of the complementary part vanishes, so
injectivity kills that part. Applying this to $n=2$ and $n\geq 3$ proves the
two equivalences, including over a finite residue field.
