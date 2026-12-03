# Adapted lower charts through projected points

This module proves two results about lower charts. The first places
target charts in an enlarged torus locus. The second is the per-chart
argument of Lemma 14.8.3. Both hold for any field $k$ with a valuation
in $\mathbb{Z} \cup \{0\}$ (written multiplicatively). The second holds
for any finite Galois extension $\ell/k$ with a Galois-invariant valuation
of the same kind whose restriction to $k$ is the $e$-th power of the
lower one.

## Torus locus of a target chart

`IntegerValuationBuildingData.IsChartTorusMap.mem_enlargedTorusLocus`
takes a split component $a_G : A \to G$ and a chart torus map from a
source chart of $G$ to a target chart of $H$ along $f : G \to H$. Every
point of the enlarged target chart then lies in the enlarged torus locus
of $f \circ a_G$. The split component factors through the maximal split
torus of the source chart. It is central, so conjugation by the source
chart element fixes it. The chart torus map then factors $f \circ a_G$
through the target maximal split torus, conjugated by the target chart
element.

## Projection of an upper adapted chart

`IsGaloisScalarExtension.exists_adaptedChart_of_projection` fixes scalar
extension maps $\theta_G$ and $\theta_H$ from the lower reduced buildings
of $G$ and $H$ to their upper reduced buildings. The scaled extension
of cocharacter directions describes both maps on apartments. The upper
building of $H$ is nonpositively curved with a root distance metric. The
remaining hypotheses are these:

* $P$ maps each upper point $q$ to the unique lower point whose image
  under $\theta_H$ is closest to $q$.
* Whenever a lower enlarged source stabilizer maps into a lower enlarged
  target stabilizer, each source chart through the source point has a
  compatible target chart through the target point. In the proof of
  Lemma 14.8.3 this is supplied by `stabilizerTorus`.
* Lower elements of trivial character valuation keep trivial character
  valuation upstairs.
* $\pi$ is an element of $k^\times$ of order $-1$, the inverse of a
  uniformizer.
* $G$ is quasi-split and the lower source torus is a maximal torus
  containing the maximal split torus of the source chart.

Fix a lower source chart $(g, x_0)$ whose reduced coordinate extends to
an upper source chart with any central coordinate. For every upper
adapted target chart of the extended source chart, the theorem gives a
lower adapted target chart for $(g, x_0)$. Its base point has reduced
part $P$ of the upper base point and any prescribed central part.

The upper chart gives, for each lower cocharacter direction $w$, the
reduced upper point $q(w)$ at the scaled extension of $w$. Equivariance
of $\theta_H$ and uniqueness of minimizers make $P$ equivariant under
$H(k)$.

An element of the lower enlarged source stabilizer at the translate by
$w$ has trivial character valuation, and this remains true upstairs.
By equivariance of $\theta_G$ it fixes the upper source translate. Upper
adaptedness makes its image fix $q(w)$. Equivariance of $P$ makes the
lower image fix $P(q(w))$. Functoriality of the character valuation
kernel gives the enlarged stabilizer inclusion for every lower target
central part. The compatibility hypothesis then supplies a compatible
lower target chart through $P(q(w))$.

`IsGaloisScalarExtension.normalizer_relation` lifts each lower source
normalizer relation to the upper source chart. The upper normalizer
relation of the adapted chart then relates the corresponding values
of $q$.

In a compatible lower target chart, let $p(w)$ be the image under
$\theta_H$ of its reduced translate by $w$. Both $p$ and $q$ have
constant speed along real cocharacter lines by
`KPApartmentData.chart_line_dist`. Let $\nu$ be an integral cocharacter
of the source torus. Its value at $\pi$ translates the lower source
chart by the unit lattice step in direction $\nu$. The resulting
normalizer relation moves $q$ by the extended image of the conjugated
point. The chart torus map moves $p$ by the same element. The
comparison `dist_eq_of_lattice_translation` therefore makes
$\operatorname{dist}(p(w), q(w))$ constant in $w$.

Choose the compatible lower chart through $P(q(0))$. For each $w$,
choose a compatible chart through $P(q(w))$ and move its starting
coordinate by the negative of the image of $w$. The moved chart reaches
$P(q(w))$ at parameter $w$. Both distances are constant in the
parameter, and $P(q(0))$ minimizes the distance to $q(0)$. So the first
chart also reaches a closest point to $q(w)$ at parameter $w$, and
uniqueness identifies that point with $P(q(w))$.

The projected translates now inherit the stabilizer inclusions of the
lower compatibility step. They also inherit the reduced normalizer
relations through equivariance of $P$. The central coordinates of these
relations follow from the lower chart torus map
(`IsChartTorusMap.smul_chart_eq_of_fst`). Surjectivity of the enlarged
translation map of the source chart gives the normalizer orbit
condition.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Lemma 14.8.3 and its proof (printed pp. 507–508, PDF pp. 538–539),
with the scalar-extension map of §7.9.2 and Lemma 14.8.1 for the
compatible lower charts. Kaletha and Prasad show that translation by
$V(S)$ commutes with taking closest points, using the isometric action
of $V(S)$ on the loci fixed by $S$. The Lean proof does not construct
that action. It compares the periodic distance between the two charts
instead.
