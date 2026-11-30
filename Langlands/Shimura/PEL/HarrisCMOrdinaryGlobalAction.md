# The finite marked action scheme of an ordinary datum

For an ordinary polarized datum over a locally noetherian base with
positive polarization index, the affine frames of its canonical cubic
cover the base. On each frame chart, the cubic embedding constructs an
actual endomorphism scheme with its graph polynomial pieces. The Zariski
descent of the actual relative endomorphism functor gives the global
representative `Datum.cubicGraphEndomorphismRepresentation`.

For the ordinary datum of the Harris dimension over the CM field,
`ordinaryMarkedActionRepresentation` cuts out the closed action
equations on the global representative, then the clopen compatible
marking locus. With duality base-change naturality, finite étale torsion
and a compact open level equal to the congruence subgroup at the marking
modulus, its points on all locally noetherian tests classify actual
actions satisfying the normalized determinant, Rosati and marking
conditions.

Finiteness over the whole ordinary base uses division and the uniform
positive square index for the polarization. On each affine frame the
natural comparison of direct and successive marked
actions identifies the pullback of the global locus with the finite
affine marked action scheme. The identification is an isomorphism of
actual schemes because the two locally noetherian representatives lie
in the full category of tests. Transport of the finite structure map
then proves finiteness over the original ordinary base.

## Dependencies

- `globalRelativeEndomorphismRepresentation` in
  `Langlands.AbelianScheme.RelativeEndomorphismOpenCoverGluing` glues the
  chart representatives `projectiveEndomorphismGraphPieces` of
  `Langlands.Shimura.PEL.HarrisProjectiveEndomorphismGraphPieces`, taken
  along the affine charts of `Langlands.Shimura.PEL.HarrisCubicGraphAffineChart`.
- `CompatibleMarkingLocus.compatibleMarkingLocusIso` in
  `Langlands.Shimura.PEL.HarrisCMCompatibleMarkingLocus` gives the clopen
  locus and its point comparison on the glued scheme.
- `PrincipalFiniteActionChart.isFinite_compatibleMarkingLocus` in
  `Langlands.Shimura.PEL.HarrisCMPrincipalFiniteActionChart` gives
  finiteness on one affine chart; its inputs are the division hypothesis
  and `HarrisPrimitiveOrdinaryDegreeUniform`.
- `harrisOrdinaryMarkedActionBaseChangeIso` in
  `Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedActionBaseChange` compares
  the marked action functor of the base change with the restricted
  functor.

The private helpers in the module identify the restricted test points of
a pulled-back object with those of the original object through the
pullback adjunction, and recover an isomorphism of locally noetherian
objects from an isomorphism of their test points by the Yoneda lemma in
the full subcategory of locally noetherian tests.

Harris–Taylor, *The geometry and cohomology of some simple Shimura
varieties*, §III.1, printed pp. 90–91, formulates the characteristic-zero
moduli problem with a rational action of the algebra on the abelian
scheme up to isogeny. Kottwitz, *Points on some Shimura varieties over
finite fields*, J. Amer. Math. Soc. 5 (1992), §5, defines PEL moduli
problems and states their representability for small levels. The
integral order actions classified here belong to the Library's derived
presentation by integral Tate-normalized representatives, and the
finiteness argument over ordinary moduli is derived; neither source
carries it out.
