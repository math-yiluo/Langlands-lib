# Connected families in a subgroup

Let \(F\) be a subgroup functor of a group scheme \(G\) over a field \(k\).
`SubgroupFunctor.InConnectedFamily F x y` means that the two \(k\)-points
of \(G\) arise by evaluating a single \(q\in F(T)\) at two \(k\)-points of
a preconnected \(k\)-scheme \(T\). The marked points ensure \(T\) is nonempty.
`JoinedByFamilies` is the reflexive transitive closure of this relation.
The empty chain is allowed even for an ambient point outside \(F\).

`ConnectedFamiliesStatement` concerns an algebraically closed \(k\), a
representative \(i:H\to G\) of \(F\) with \(H\) locally of finite type,
and a homomorphism \(f:Z\to H\). Suppose every point of \(F(k)\) is joined
by such a chain to the image in \(G(k)\) of a point of \(Z(k)\). Then the
underlying scheme map of \(f\) induces a surjection on connected components.

This is a criterion for the component surjectivity in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.3, Corollaire 2.3.2, p. 32.
It isolates the role of connected families in the centralizer. Allowing
general parameter schemes accommodates both polynomial families and families
parametrized by tori.
