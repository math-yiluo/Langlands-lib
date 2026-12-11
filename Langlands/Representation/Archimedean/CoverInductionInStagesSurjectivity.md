# Surjectivity in stages from a compact-equivariant Levi section

Let a minimal parabolic refine the given parabolic. A smooth section of
the target restricts along each translate of the covering Levi to a
section for the full parabolic of the Levi. Suppose a continuous linear
map lifts these Levi sections to normalized sections for the minimal
pair on the Levi, commutes with the lifted Levi compact, and lifts
evaluation at the identity through the Levi intertwiner.
The map `fullLeviSectionLift` evaluates the lifted restriction at the
identity for each ambient translate.

The compact derivative coordinates of a translated restriction are
differentiable in the translate variable. The bounded composition lemma
therefore makes evaluation of the lifted restriction at the identity
smooth in the translate. Compact equivariance identifies evaluation on a
right translate by a Levi compact element with evaluation at that element
in the lifted restriction. This gives right covariance on the ambient
compact, since the inducing group of the minimal pair maps onto the
ambient minimal inducing group. Minimal Iwasawa extension produces the
source section from this smooth compact function.

On the Levi translates through ambient compact points, the extended
source and the original lifts agree on the Levi compact. Injectivity
of minimal compact restriction identifies the two Levi sections. The
identity for the lift then gives the prescribed image on the ambient
compact. This proves the surjectivity needed in the double induction
argument of Bernstein–Krötz, §11.3, proof of Theorem 11.5.
