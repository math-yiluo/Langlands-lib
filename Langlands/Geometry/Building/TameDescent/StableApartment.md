# Comparing apartments by their split tori under tame descent

`IsTameDescentEmbedding.maps_apartment_of_stable_torus` applies to a valid
building assignment, a finite extension of nonarchimedean local fields, a
compatible Galois building action and a tame descent embedding. Write $m$ and
$h$ for the translating elements of the two apartments. Assume that the group
$hS_l'(l)h^{-1}$ of rational points of the translated maximal split torus
upstairs is stable under Galois conjugation and contains the extended points
of $mS(F)m^{-1}$ downstairs. Here $S$ and $S_l'$ denote the distinguished
split tori in the two building data. Then the embedding maps the apartment
translated by $m$ into the one translated by $h$.

The proof derives this from the convexity criterion in `TorusInvariantConvex`.
For any map affine from each translated chart into some target chart, the
preimage of the target apartment is convex in every chart. Indeed, the
segment in the image chart agrees with the one in the target apartment
because the endpoints agree. The proof uses
`translatedApartmentMap_lineMap_eq` for a root metric realization. When the
map intertwines the action of each point of the source torus with that of a
point of the target torus, this preimage is also stable under the source
torus. Translating back by the source chart representative, the criterion
then applies as soon as the preimage is nonempty.

Apply this argument first to each Galois building automorphism upstairs.
Surjectivity gives nonemptiness, and semilinearity and the stability hypothesis
give the required compatibility of torus actions. Thus the apartment
translated by $h$ is stable. To see that the induced action in its chart is
affine, compare the image chart and the original chart. Their ranges agree
by stability under the automorphism and its inverse, so their transition is
given by the normalizer. Injectivity of the chart gives the action laws.
`exists_fixed_of_finite_affineAction` now yields a common fixed point.

The range clause of the descent embedding places this fixed point in its
image. This gives nonemptiness for a second application of the argument,
this time to the embedding itself. Equivariance and the inclusion of torus
points give the desired containment of apartments.
