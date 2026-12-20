# Picard strata for the line bundle twist of the Chevalley base

`TwistedPicardStrataStatement` specializes `HitchinPicardStrataStatement`
to the Chevalley bundle, its cameral map and its Weyl action in Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), §§5.4.7–5.5,
pp. 97–99, and the first assertion of §6.1, p. 104.

## Input over the ground field

Take a reduced based root datum in good characteristic, a smooth proper
geometrically connected curve $X_0$ and a line bundle $D$ on it. Use a
toral twist with compatible dilation and Weyl group scheme. A finite
étale surjection $P_0$ represents the outer torsor by a universal frame.
The map `E.twistedCover D`, the regular open `E.twistedRegular D`, the
action `W.twistedAction E D` and the deck sections of the frame determine
the cameral geometry. The finite type scheme $A_0$ represents sections
of `E.twistedBase D`. Evaluation gives the universal parameter.

The smooth commutative group over this Chevalley bundle is affine and
comes with a smooth relative identity component. A chart of the full
group over the regular open is required to respect the deck action. In
the application these data come from the regular centralizer.

## Geometric input

Pass by an integral surjection from an algebraically closed field spectrum
to a smooth projective geometrically connected pullback curve. Pull back
the groups, inclusion and full chart. For an algebraically closed field
$K$ of characteristic zero, use the cocharacter action
`cameralRepresentation α` of the semidirect product of the Weyl and outer
groups. At a dual point $κ$, `cameralReflectionSubgroup α κ` is generated
by the Weyl reflections whose coroots have value one under $κ$.

The individual computations of §4.10 are hypotheses, expressed by
`SplitPicardFormulas` with this action and these subgroups for every
compatible neutral chart. Both rigidified Picard functors on each pointed
parameter are assumed to have smooth group scheme presentations.

## Conclusion

The geometric cameral map is invariant and its chart respects the deck
action. The geometric and original generically regular bases form the
specified pullback with integral surjective projection. The original base
has a unique open characterized by finiteness of the full Picard component
group at geometric points.

On the geometric regular base, extension of structure group induces an
epimorphism from the component sheaf for the neutral model to that for
the full group. There is a universal cameral normalization. For every
mark one obtains a radicial stratification of the pointed normalization
map and monodromy labels of the strata. `OnPointedChart` identifies the
restrictions of both component sheaves with the corresponding sheafified
cocharacter quotients, compatibly with the two projections and extension
of structure group. The pulled back anisotropic open has exactly those
strata whose monodromy fixes no nonzero cocharacter, with their induced
order.
