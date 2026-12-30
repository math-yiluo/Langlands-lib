# A common compact subgroup for even orthogonal intertwining operators

`Langlands.Endoscopy.GenericIntertwining.OrthogonalWeylCompactStatement` fixes
a p-adic field $F$, an integer $m\ge 0$ and $d\in F^\times$ for the rational
model of dimension $2m+2$ with binary plane of discriminant $d$. It asserts the
existence of a compact open subgroup $H$ of the ambient general linear group
with the following properties.

* Over any extension field $L$ of characteristic zero in the indicated universe,
  choose a square root $\rho$ of $d$. If $g\in\mathrm{GL}_{2m+2}(F)$ has the
  Tits matrix of a signed permutation in the split basis `splitting` for $\rho$,
  then $g\in H$. This is a membership assertion for rational matrices. It does
  not assert that all signed permutations descend.
* For both $G=\mathrm{SO}_{2m+2}$ and $G=\mathrm{O}_{2m+2}$ the intersection
  $K=G(F)\cap H$ is compact open and $G(F)=QK$ for each parabolic $Q$ in
  `parabolicsWithLevi`, for all choices of Levi. The full group uses
  `fullParabolic hf` for every proof `hf` of `FullParabolicStatement`, hence
  the standard parabolic is the one defined by `stableFlag`.

This auxiliary statement gives a single compact picture throughout the Weyl
product of AGIKMS, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6.
Its mathematical inputs are the two cases of even special orthogonal Iwasawa
decomposition in `EvenOrthogonalSplitIwasawaProof` and
`EvenOrthogonalNonsplitIwasawaProof`, the explicit change of basis in
`TitsEvenGeometry` and the reflection in `TitsEvenEpsilonProof`. In the split
case the two wing bases differ by a permutation. In the nonsplit case the
rational representatives preserve the norm lattice on the binary plane.
The reflection permits the same compact subgroup of the ambient group to
serve both components.
