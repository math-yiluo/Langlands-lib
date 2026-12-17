# From geometric Picard formulas to the normalization strata

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
(p. 72), §§5.3–4 (pp. 94–97) and the opening of §5.5 (p. 98), describes
the two component groups using the pair attached to a marked normalized
split cameral curve. `MarkedPicardModelsStatement` isolates the passage
from those individual descriptions to the input for the two component
sheaves. It is a derived statement.

`SinglePicardFormula` is about one geometric parameter and two lifts of
its mark. Given affineness of the specialized group, the formula requires
a surjective homomorphism from the cocharacter group to the components
of its torsors. Pulling back characters along this homomorphism has image
exactly the specified set of dual points. Every torsor obtained by a
framed modification with the prescribed character values must have the
corresponding component class. This last condition identifies the map
used for interpolation in Proposition 5.5.1.

`SplitPicardFormulas` requires both formulas for every geometric curve
with a regular mark and a pair computed by `IsSplitCameralPair`. The
neutral formula uses the fixed points of the stabilizer. The full formula
also requires containment of inertia in the subgroup `W₀` at the dual
point. The representation on cocharacters and `W₀` are inputs. In the
application the latter is the Weyl group of the connected centralizer,
viewed in the semidirect product. The formulas here are hypotheses on
points over the specified coefficient field.

The base field is algebraically closed, the curve smooth, projective and
geometrically connected, and the parameter family of finite type. The
finite flat cover, the action over the regular locus, the splitting data
and invertibility of the Weyl group order are as in `PointedMonodromyStatement`.
The two smooth groups have regular torus charts. The full group is affine
with geometrically connected fibres over the regular open, and the second
group is its relative identity component. Smooth group presentations of
both rigidified Picard functors on each pointed family are assumed.

The conclusion gives a universal cameral normalization on the generically
regular base and normalization strata after each pointed pullback. For
every frame over the mark and every such radicial stratification there
are `MarkedPicardModels` using those strata, that frame and the given
charts. Their monotone labels satisfy `IsPointedMonodromy`, including its
comparison at every geometric point. No maximality of the generic pair
is needed here. The sheaf constructions using these models are stated in
`PointedPicardSheaves` and `RegularPicardSheaves`.
