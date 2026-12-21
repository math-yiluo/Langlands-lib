# Uniform comparison of the local Picard actions

`Langlands.Ngo.Local.springerApproximation` proves
`SpringerApproximationStatement`, the formulation of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), Proposition 3.5.1, p. 43, for the twisted Kostant data on the
power series disc.

Transport good characteristic to the chosen root datum by invariance
of the Coxeter bound under the root datum equivalence. Choose the
descended Weyl group, the twisted fixed model and its root subgroup.
The compatibility of the two actions on characters lets us apply
`cameralTwistedComparison` to identify the Kostant centralizer with
this subgroup. The resulting normalized cameral evaluation satisfies
the root condition by `TwistedRoot.evaluation_isRoot`.

For the generically regular parameter $x$, these data give a single
$N>1$ by `CameralFrameMap.uniform_actionIso`. Now take any finite
extension $k'/k$ and any integral parameter $d$ congruent to the
pullback $c$ of $x$ modulo $t^N$. With `baseParameter` for $c$, the
pullback identity holds by definition, so the given congruence is
exactly the reduction equality needed for the comparison. Apply the
comparison to `DiscScalars.probe`, the disc with ring
$(k_v\otimes_k k')[[t]]$. This gives an isomorphism of actions from
the one at $c$ to the one at $d$ on this disc.

The orbit of the Kostant section lies in the regular open by
`twistedRegularOrbit`. With this inclusion, `compareExtended` takes
the inverse comparison, restricts it to the tests $k_v\otimes_k R$
for $k'$-algebras $R$, and composes it with `baseIso` at $c$. The
result goes from the action at $d$ to the base change of the original
action at $x$. Its `Picard.ActionIso` supplies natural isomorphisms of
both Picard groups and affine Springer fibres that intertwine twisting
on every test algebra.
