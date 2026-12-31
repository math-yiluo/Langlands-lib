# Comparing translations on the geometric subspace

`ArcTranslations` records the compatibility of ordinary and stable
translations used in the central deformation argument of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.4–8, pp. 303–309. The comparison here is a consequence of
`shiftTransport`, `regularComparison`, `weightedShift` and the
uniqueness of logarithmic constants along `PairedArcs`. The geometric
domain uses the orbital support formulation of I.5.1, pp. 119–120 and
I.5.4, pp. 129–130.

Let $D$ give the map between the two split centers. Write $a(x)$ and
$b(y)$ for the two translations and $T^*$ for the transpose of transfer.
The hypotheses require translation of the full Levi rows with multiplier
one near the identity, continuous maps on the stable class space inducing
the action of $b$, and a geometric central torus action for the composite
with $D$. The source arrangement $S$ occurs in that action. Neither
an orbit decomposition of the restricted characters nor small coordinates
in a simple system form part of `ArcTranslations`.

## One distribution

Assume the equisingular local expansions `H.Germs` and the scalar
identity on the ambient strongly regular locus. For a stable geometric
$\delta$, `shifted_eq` proves, for generic $x$ close enough to one,

$$
 r^E(b(Dx)\delta)=r(a(x)T^*\delta).
$$

The translated full rows give commutation of transfer. The geometric
action puts $b(Dx)\delta$ in the span over equisingular classes.
Restriction of the matching to the ambient regular locus provides the
local support and detection conditions for `regularComparison`.
The neighborhood may depend on $\delta$.

`compare_at` further takes a matched pair of arcs, an ordinary descent
calculation whose space contains $T^*\delta$, and the auxiliary shift
data for $\delta$ at every node. `weightedShift` gives the two expansions
with constants $r(T^*\delta)$ and $r^E(\delta)$, including the stable
subtractions and the induced endoscopic sum. `PairedArcs.constant_eq`
then gives equality of these unshifted values.

## All geometric distributions

`eq_iff_regular` takes ordinary `UnitDescent` and auxiliary `UnitMotion`
calculations on subsets of the respective arrangements. It also requires
convergence of the stable class motion to the identity and a derivation
of `H.Germs` given unitarity of the ordinary and auxiliary characters.
The calculations supply this unitarity. Separation on each arc allows
enlargement to the common arrangement on that side. Transfer preserves
geometric support by `geometricTransfer`, so the enlarged ordinary space
covers every transfer. `auxiliaryRows` supplies the required shift data.
Applying `compare_at` and linear extensionality gives equality of the two
unit forms on the stable geometric subspace. The reverse implication is
`regular_of_eq`, evaluation at ambient regular points.

All these statements use the forms and measures in the same induced
datum over a nonarchimedean local field of characteristic zero. Construction
of the translations, paired arcs and the local integral calculations
remains an input to this comparison.
