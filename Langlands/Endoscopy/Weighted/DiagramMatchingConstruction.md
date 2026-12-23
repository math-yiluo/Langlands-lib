# Construction of the compact matching family from the ambient diagram

`DiagramMatchingConstructionStatement` combines the Levi construction of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2, pp. 147–150,
the correspondence of §5.3, pp. 150–151, and the rational representatives
of §5.4, pp. 152–154, through (4). It keeps the intermediate choices so that
both the matching map and the smaller Levi use the same coordinates.

## Geometric inputs

Work in characteristic zero with `WaldspurgerGroupBound F D.G` and a
regular row with its model and ambient unit position. The origin has a
pinning and a fixed regular direction. A `RegularDiagramFibre` gives the
torus description of the argument $\gamma$ and bounds both centralizers.
An `IntegralRepresentative` positions its Jordan factors by a geometric
conjugation, preserving rationality of the product and the matching locus.
The input `DiagramUnramified` is taken at the positioned prime-to-$p$ factor.

The ambient data specify the Lie correspondence, the reference tori with
the same automorphism and projection, and a `DiagramLeviPosition`. The
latter gives the ambient cover, a dominant fixed cocharacter and the
root and Galois conditions for its face. Both ambient chambers are rational.
The source and the barred simply connected group in the Lie correspondence
are quasi-split. The geometric centralizer comparisons are required for
each realization of the specified standard face. This lets one choose
the representative of that Levi independently of the comparisons.
`DiagramReferenceRegular` specifies the signed restricted roots at the
torsion coordinate and tests the original argument against the ambient
roots. See *Endoscopie tordue*, manuscript pp. 27–28 and §3.8, p. 36.

## Construction

The theorem `DiagramMatchingConstruction.of_components` proves the reduction
to five component statements. `DiagramCentralizerLeviStatement` constructs
the two standard Levis. The upper one is the preimage of the lower one
under the ambient cover. The restricted map goes from the upper to the lower
Levi. The result records its torus and root coordinates, including the
indices of the barred roots. `DiagramGeometricAlignmentStatement` realizes
the two comparisons over the ground field, with charts realizing the
differential. The inverse differential enters the Lie parameter.

Conjugation by $y$ changes the conjugator $r$ in the root test back to
$y^{-1}r$. `DiagramReferenceRegular.regular` then moves the tests to the
chosen charts. `IntegralMatching.exists_at` uses
`DiagramGeometricClassStatement` and `DiagramMatchingClassesStatement` to
give the parameter at the positioned argument and the class enumeration
on the original row. This enumeration includes the support assertion and
the multiplicity $h/[Z_M(\delta)(F):M_\delta(F)]$ on the image of the
surviving pairs. Finally `CommonTwists.exists_of_matching` uses
`DiagramCommonClassesStatement` with the rational chambers of the two
faces and the based restricted map. Its smaller Levi and representatives
are common to all surviving twists. The resulting `twists.family` retains
the labels and multiplicities with a single Lie index set.
