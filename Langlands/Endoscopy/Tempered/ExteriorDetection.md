# Applying twisted transfer to the full packet

The theorem `exteriorDetection` proves `ExteriorDetectionStatement` by
using the matrix realization of the even orthogonal group, the packet data
and the analytic transfer hypotheses to construct every component of
`ExteriorDatum` for the reflection `M.epsilon`, the radical `M.radical`
and the character `M.character ψ`. The argument specializes the
finite-family part of `Outer.twistedGeneric` to the packet's own
labels. The dimension bound that this specialization needs comes from
`exteriorRestriction` in the module `ExteriorRestriction`.

## The matrix datum

The private lemma `matrixDatum` transports the orthogonal reflection
through the source isomorphism `M.src` and proves four facts.

- By `M.src_component`, the reflection lies outside the identity subgroup
  if its image under `M.src` lies outside the special orthogonal group.
  This image is `EvenOrthogonal.epsilon (p+q) d`, of determinant $-1$
  (`EvenOrthogonal.notMem_special_iff`, `EvenOrthogonal.matrix_det`,
  `EvenOrthogonal.det_epsilon`).
- Its square is one, by injectivity of `M.src` and
  `EvenOrthogonal.epsilon_sq`.
- The radical lies in the identity subgroup because membership in the matrix
  unipotent subgroup includes membership in the special orthogonal
  group, which `M.src_component` identifies with the identity subgroup.
- Conjugation by the reflection preserves the radical and its
  character (`Outer.Preserves`). For $u$ in the radical, the first part
  of `EvenOrthogonal.evenWhittaker` gives a unipotent matrix $y$ with
  $\varepsilon M.\mathrm{src}(u) = y \varepsilon$ and the same Whittaker
  value as $M.\mathrm{src}(u)$. The inverse isomorphism carries $y$ back
  to an element of `M.radical`. The character value is unchanged because
  `M.character ψ` is the
  matrix Whittaker character composed with `M.src`.

## The residual component

`EvenIndex` writes the index of the parameter as an even orthogonal index
of rank $p+q+1$. Hence the kind of the packet group is `evenO` and its
degree is positive, so the packet table's component formula
`B.components` gives the identity subgroup index two. The private lemma
`componentSign` builds, for a subgroup of index two, the complex
character equal to $1$ on the subgroup and $-1$ off it; it is
multiplicative because a product lies in an index-two subgroup exactly
when both factors lie in it or both lie outside it
(`Subgroup.mul_mem_iff_of_index_two`).

These facts give the second alternative of `ResidualComponent` at $s$.
For the `evenO` packet, `localIndependence` gives independence and
`PacketTable.splitComponentTests` gives the component test decomposition.
The proof combines these results with the determinant action hypothesis
and the sign character just constructed. Since $s$ lies outside the plus
subgroup, the chosen exterior element is the reflection.

## The dimension bound and the detector

The reflection is not the identity, since it lies outside the identity
subgroup. Applying the second part of `exteriorRestriction` to the paired,
multiplicity-free packet, this residual component, the radical inside the
identity subgroup and the connected multiplicity hypothesis gives
`Outer.AtMostOne` for the radical and its character at every full packet
occurrence. This is the last component of `ExteriorDatum`.

For `DetectsOuterGeneric`, apply the finite-family part of
`Outer.twistedGeneric` to the family of packet labels. Its members are
tempered by the hypothesis `B.TemperedMembers x`, the presentation of the
packet is part of `B.Paired x`, and the multiplicity bound is the one just
proved. It returns a test $\varphi$ on the identity subgroup and a target
test $y$ such that the coset test `outerTest (B.group x) M.epsilon φ` is
supported at $s$ and matches $y$, the value of $y$ is one, and the full
trace of the coset test on each label acts on the functionals by
`Outer.ActsBy`. Taking $n = 1$, coefficient one, this coset test and $y$
in `DetectsOuterGeneric`, the sums over `Fin 1` reduce to the single
term, which gives the required endoscopic value one, the vanishing of the
trace on zero spaces of functionals and the action identity on each
space of functionals.
