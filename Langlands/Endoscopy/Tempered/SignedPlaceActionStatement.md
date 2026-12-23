# Two Whittaker equations for a signed packet table

`Langlands.Endoscopy.Tempered.SignedPlaceActionStatement` is a conditional
application of the Levi comparison to the two cases of the normalization
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, Theorem
1.8.1(1), p. 27. It addresses the generic action in Appendix D.2,
pp. 181–182. The use of the paired distribution to determine the
extension comes from §1.10, p. 30 and Lemma 6.3.1, pp. 106–107.

## Common hypotheses

Fix a `TablePlace` $P$ with nonarchimedean ambient group. Its presentation
$p$ is proper, its parameter is tempered, and its word $z$ has a signed
permutation $w$ preserving the block labels and a residual element $s_0$.
`TablePlace.SignedSource` uses this same presentation, word and operator
table throughout.

* The residual packet is paired and multiplicity free. Assume ECR2 on
  smaller tempered keys with this residual index. The representative
  $\epsilon$ and the residual Whittaker datum $(N_0,\xi)$ use
  `ResidualComponent` and `ResidualSelection`. A nonidentity shift also
  needs positive residual degree, injective pairing and the exterior
  detector. Alternatively, at split $O(0)$ assume `TrivialEndpoint` and
  $\epsilon=1$. In this case the residual degree forces every component
  element to vanish. There is no requirement of an exterior point.
* On the smaller general linear blocks use irreducible standard sources,
  the specified Whittaker data, `TemperedGLCoordinates` and descended
  twists. The lifts act by the prescribed signed automorphisms. The
  general linear subgroup $A$ projects into the block subgroups, and
  its character $\alpha$ agrees on each coordinate axis with the
  corresponding block character.
* `CoTempered.LeviProduct.Matching` assumes the full paired trace
  normalization, one nonzero general linear comparison, product matches
  for supported residual tests with the indicated tensor relations and
  a zero transfer on the complementary component in even orthogonal
  type. It uses the translated test for $(1,\epsilon)$ and the formal
  row index, including at $O(0)$. Together with the smaller residual
  identity these are inputs for determining the extension by character
  independence.

## Conclusions

For each supplied ambient datum $(N,\eta)$, `SignedSource.Ordinary`
requires a nonzero inducing functional on $A\times N_0$ at each generic
induced class, a realization with representative $(1,\epsilon)\dot w$,
and `TableEquationData` there. This includes the ordinary Jacquet
equation and either the one-dimensional condition or the two-component
geometry and dimension bound. Then **every** $(N,\eta)$-functional
$\ell$ on each full induction satisfies
$$
  \ell(R.\mathrm{selfMap}(p,z,c)\,y)=\ell(y).
$$
This form permits passage to a connected selection by `SelectedActionStatement`.

For the second implication also assume the identity subgroup is
nonarchimedean. `SignedSource.Exterior` requires an even orthogonal
ambient group, an exterior component after the Arthur shift, a splitting,
a preserving exterior involution $\delta$, the ambient detector, the two
packet multiplicity bounds, the heredity data `InducedWhittaker.Branch`
and the exceptional Jacquet equation `OuterEquationData` with the same
Levi representative. The conclusion `P.OuterData` includes the equation
with $R.\mathrm{ind}(p,c)(\delta)$ applied to $y$ before the self-map
and the total Whittaker dimension two counted with residual occurrences.

The implications use their respective Jacquet hypotheses independently.
The statement does not construct the packet, transfer or analytic data,
or assert that an arbitrary word in a connected normalizer gives lifts
on the full Levi.
