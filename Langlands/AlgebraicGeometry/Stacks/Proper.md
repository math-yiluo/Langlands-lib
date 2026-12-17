# Properness and a geometric homeomorphism criterion

## Structural properties

`IsSeparatedStack F` tests the diagonal over each scheme `T` with a pair of
objects. The presheaf of their isomorphisms in the groupoid case must have
an algebraic space model proper over `T`, using `IsProperMorphism` for its
structural morphism. This implies representability of the diagonal by
algebraic spaces. `LocallyOfFiniteTypeStack` and `FiniteTypeStack` ask for a
smooth presentation by a scheme locally of finite type and of finite type,
respectively, over the base. In the latter case quasi-compactness concerns
the map of the presenting scheme to the base. The comparisons in `BaseChange`
transport these three properties along any morphism of base schemes.

`UniversallyClosedStack F` requires the structural map on `Points` to be
closed after every scheme base change. `IsProperStack F` combines the Artin
stack condition, separatedness, finite type and universal closedness.

A map from a proper scheme `U` to `F` which is surjective on points after
every scheme base change implies `UniversallyClosedStack F`. Indeed, after
base change, pull a closed subset of the stack back to the scheme and take
its image under the proper map to the new base. Surjectivity identifies
this closed image with the original image. This is the proof of
`universallyClosedStack_of_proper_cover`.

## The criterion used for the product formula

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), Proposition 4.15.1, pp. 85–86, concludes the proof on p. 86 using
properness of the source, separatedness of the target and the equivalence
on points over the algebraic closure of the finite field.

`ProperDMHomeomorphismStatement` isolates this implication for a morphism
of Deligne–Mumford stacks over an algebraically closed field `k`. It assumes
a proper source, a separated target locally of finite type over `k`, and
an equivalence of the groupoids over the identity of `Spec k`. It concludes
that the continuous map on the spaces of points is a homeomorphism and that
the target is proper. The separatedness hypothesis is explicit because
`IsDeligneMumford` allows nonseparated stacks. Local finite type of the target
records the geometric setting needed to detect points by `k`-points. For
example, without this condition a disjoint extra component `Spec k(t)` would
be invisible on `k`-points. The statement concerns the topological map of
`TopologicalSpace` and does not assert an equivalence of the stacks.
