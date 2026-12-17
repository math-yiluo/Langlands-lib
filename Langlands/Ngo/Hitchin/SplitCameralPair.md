# The marked pair on a split cameral curve

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§5.4.2–4,
printed pp. 95–96, computes inertia and monodromy on the component of the
normalization through a prescribed mark. The parameter of the individual
curve here is a section over `Spec K` in the Chapter 4 family convention.

`IsSplitCameralPair` specifies the pair in inertia, stabilizer order. It
requires that the split curve be Noetherian and reduced and admit a
normalization. On every normalization the toral and splitting coordinates
must specify a unique rational mark over `Spec K`. There must be a lift of
the split action giving the indicated pair on the connected component of
that mark. Inertia uses geometric fixed points. The lemma `normalized_eq`
identifies this pair with `normalizedMonodromyPair` given the normalization
action theorem. It applies `normalizedAction_unique` to the lift in the
definition.

`SplitCameralPairStatement` compares this description with the geometric
fibre of an equivariant simultaneous normalization. It takes the parameter
on the original family, a geometric point of the parameter scheme upstairs
and its image downstairs. At a regular mark the `fiberMonodromyPair`
computed upstairs must satisfy `IsSplitCameralPair` for the restricted
characteristic and the prescribed coordinates. Here étaleness of the
splitting cover and of the toral map on the regular open makes the marked
point smooth in the geometric curve. The reduced curve family condition
is imposed on the change of base on which the simultaneous normalization
is given.
