# Moving a strongly regular Levi point into the ambient regular locus

`Langlands.Stabilization.Ordinary.Local.LeviRegularShiftStatement` takes
two connected reductive components $M,G$ over a characteristic-zero field
$k$ and a morphism $j:M\to G$ representing the dynamic centralizer of a
cocharacter $\chi$ of $G$. The cocharacter factors as $j\circ\psi$ with
$\psi$ central in $M$. For each strongly regular $x\in M(k)$,

* $\psi(t)x$ is strongly regular in $M$ for every $t\in k^\times$.
* $j(\psi(t)x)$ is strongly regular in $G$ for all but finitely many
  $t\in k^\times$.

The factor is chosen once for the Levi presentation. The exceptional set
may depend on $x$. In both groups `Component.StronglyRegular` requires
geometric semisimplicity in every matrix representation and a toral full
scheme centralizer.

## Origin

This is the algebraic regularity step in the central approximation used to
restrict the germ comparisons of Arthur, *A stable trace formula III*, §3,
pp. 31–38, to ambient-regular points. In the Levi, central translation
preserves the full centralizer. By `GenericLeviCentralizerStatement` the
ambient centralizer coincides generically with its image in $G$. The point
lies in its own toral centralizer, which accounts for semisimplicity.
This derived statement concerns rational points over fields and makes no
assertion about continuity or the values of orbital integrals.
