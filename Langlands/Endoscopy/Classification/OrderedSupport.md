# Component support on the Levi

In the parabolic convention of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.2, p. 17, the unipotent radical $N$ lies in
$G^\circ$ even when the parabolic contains an element of the other component.
`OrderedCuts.ConnectedRadicals` records this containment in all the ambient
[parabolic charts](LeviCharacter.md) at one representative.

`OrderedSupportStatement` gives three consequences of the component
conventions and the definition of the [normalized constant term](../SimultaneousTransfer/ParabolicTest.md).

1. For an outer representative in the even orthogonal case, suppose that
   each radical is contracted by a central element $b$ of its Levi, meaning
   $b^n u b^{-n}\to 1$ for every $u$ in the radical (`Cut.Contracts`).
   Then `ConnectedRadicals` holds. In every other case this containment is
   automatic from the choice of acting group.
2. `ConnectedRadicals` implies `OrderedCuts.PreservesSupport`. On even
   orthogonal groups a test supported on the indicated component has
   normalized constant term supported on the same component in the Levi.
3. For any Levi element $b$, left translation by $b^{2n}$ preserves
   `OrderedCuts.Supported` for all $n\geq 0$, independently of contraction.

These are internal support statements for [orbital descent](OrderedLevi.md)
and [Jacquet transfer](OrderedJacquet.md). Hiraga, *On functoriality of
Zelevinski involutions*, Theorem 5.6, pp. 1641–1642, uses large powers of a
negative chamber element for character comparison. The even powers here
keep a translate in the chosen component. The statements supply neither
such a chamber element nor a character estimate.

For the outer case the component subgroup has index two. Indeed a
representative outside the plus subgroup requires at least one block,
hence positive standard degree. Conjugation preserves this subgroup, so
contraction into its open neighborhood of the identity implies containment
of the radical. In the constant term the argument of the original test is
conjugate to $mu$ with $u\in N$. It therefore lies in the same component as
$m$. Finally every square belongs to a subgroup of index two.
