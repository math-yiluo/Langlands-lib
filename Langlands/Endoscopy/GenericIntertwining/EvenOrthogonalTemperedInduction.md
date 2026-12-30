# Tempered induction for even special orthogonal groups below a degree bound

`EvenOrthogonal.MatrixModel.TemperedInductionBelow` is a hypothesis on a
fixed local packet system `L`. Fix a discriminant parameter \(d\), its
quadratic character `η`, and identifications `eL` of the identity subgroups
in the packet tables with the concrete groups \(SO_{2m+2}(F,d)\).
The intended application supplies a square root \(\rho\) of \(d\) over the
splitting field to read the restricted weights, and uses the GL
correspondence `cGL` in the convention of `IsGLParameterOf`.

## Which representations are tested

`IsTemperedOccurrence` requires irreducibility of \(\sigma\) and a nonzero
intertwiner into a restriction from the full group, so that the map is
injective. It checks the discriminant character and specifies a tempered
representative of the packet parameter. On setting the extra Arthur
coordinate to one, its standard representation must be \(\phi_0\) on the
Weil group used for the GL blocks, via `baseWeilEquiv F`.

The condition applies at every standard degree \(2m+2<N\). It first
requires that any two such occurrences of the same \(\sigma\) have the
same standard L-class. This comparison forgets the choice of representative
of an outer orbit. It then requires at least one of the following.

* The representation is discrete modulo the center, and the group is
  different from the split binary torus.
* The representation embeds in normalized smooth induction for a standard
  flag with a positive last cut and no wing. `IsTemperedBlockLeviParameter`
  supplies the GL blocks and the residual constituent for the same `L` and
  `eL`. That constituent is discrete modulo the center. This alternative
  permits an anisotropic binary residual torus.
* The representation embeds in normalized smooth induction from a wing,
  with only GL blocks as in `IsTemperedWingLeviParameter`. In particular
  the split binary torus itself uses this alternative. Its only block is
  \(GL_1\), its unipotent radical is trivial, and the two standard lines
  have mutually dual characters.

In each induction alternative `IsStandardBlockSum` requires one change of
basis for **all** Weil and Deligne group elements. It identifies \(\phi_0\)
with the direct sum of the full spaces `X χ` over the distinct restricted
standard weights, including weight zero. The zero space has dimension zero
in the wing case. The only representation maps in the induction alternatives
are embeddings into smooth induction. The hypothesis makes no assertion
about a product of operators between parabolics.

## Origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), Theorem 1.5.1(b) and the following paragraph,
p. 42, describe disjointness of tempered packets on outer orbits. The
comparison of tempered induction with the endoscopic classification just
before Proposition 6.6.1 on p. 355 explains the embeddings. The dual Levi
embedding at (2.3.4), p. 80, supplies each GL summand and its dual. In the
split binary case this is the usual diagonal realization of the torus on
two isotropic lines. The three alternatives express the lower-degree input
for the reduction preceding (2.3.11), p. 83, on the matrix groups. The
module defines this hypothesis without asserting it for every packet system.
