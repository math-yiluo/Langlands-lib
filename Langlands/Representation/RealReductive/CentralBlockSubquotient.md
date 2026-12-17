# Recognizing an admissible generalized central block

For a real reductive group of inner type, let $V,Y$ be admissible
$(\mathfrak g,K)$-modules. Suppose $Y$ occurs as a subquotient of $V$ and
all its vectors lie in the generalized eigenspace for the same function
$\chi$ on the enveloping center. Then a $(\mathfrak g,K)$-injection
$V_\chi\to Y$ is an isomorphism. This gives a criterion for identifying the
entire translated block when $V$ is a tensor product and induction produces
$Y$ as a subquotient.

`GKModule.toPairModule` repackages the actions and their compatibility for
the pair-module definition of `OccursAsSubquotient`. In that definition the
modules have carriers in one universe. Write $j:T\hookrightarrow V$ and
$q:T\twoheadrightarrow Y$ for the two witnesses. Restriction to $K$ gives a
section $s$ of $q$ by compact semisimplicity. Admissibility passes to $T$
along $j$. The inner-type condition ensures that $K$ fixes the center, so
`isEnvelopingCenterFinite_of_admissible` gives local finiteness of the
center on all three modules.

`exists_compactInjection_generalizedCentralBlock` uses the resulting
projections $p_V,p_T,p_Y$ to construct $p_Vjs:Y\to V_\chi$. This map
commutes with $K$. Naturality gives $p_Vjs=jp_Ts$ and
$q p_Ts=p_Yqs=1_Y$, proving injectivity. The section need only respect $K$.

Finally `isEquivalent_generalizedCentralBlock_of_subquotient` uses
`RealSwapSurjective.surjective_of_injective` on the given injection and
this compact injection in the opposite direction. The dimension comparison
on compact multiplicity spaces proves surjectivity, so the original joint
intertwiner supplies the required equivalence.
