# The two comparisons for a completed local Picard quotient

`completedTorusComparison` proves [the torus comparison
statement](CompletedTorusComparison.md) `CompletedTorusComparisonStatement`.
This is the torus calculation on points for Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemmas 3.9.4 (printed p. 51) and 8.2.4 (printed
p. 143), using a lift of geometric Frobenius.

Fix a smooth integral model $M$ with geometrically connected fibres. Its
special fibre is connected by base change
(`connectedSpace_baseChange_of_geometricallyConnected`). The torus is affine
and locally of finite type, so `completedPicard` supplies the integrality
condition on the completed field, a map $j$ on unramified points and a
comparison conditional on a component map. Choose a bounded model and
apply `completedComponent` to this very $j$. It identifies the quotient for
the neutral model with $Y_I$, where $Y$ is the cocharacter lattice and $I$
is inertia. Composing with the projection from the quotient for $M$ gives a
surjective, Frobenius-equivariant map $q$ with the Kottwitz formula. Taking
the first power in the Lang assertion gives the required solutions in
$\ker q$: every $k$ with $q(k)=1$ has the form $d\,s(d)^{-1}$ with
$q(d)=1$.

`jointComparison` uses these facts twice, for the same $j$, the same bounded
model and the same $q$. First, the comparison in `completedPicard` gives
triviality on inertia and the unique identification of first cohomology with
torsion twists by Frobenius evaluation. Second, `torusTwists` applies
`frobeniusCoinvariants` to $q$. The finite splitting field gives local
constancy of the action and finite generation of $Y$
(`cocharacter_finite_locallyConstant`), hence finite generation of $Y_I$.
The lift satisfies the Frobenius condition by `localFrobenius`. This
identifies all twists with $Y_\Gamma$ by the formula on representatives and
provides the compatible map on torsion.
