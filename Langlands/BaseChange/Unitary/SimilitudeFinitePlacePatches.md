# Transporting representatives at finite places

These are finite-place applications of `nonempty_similitudeFibrePatch`. For a
regular elliptic point and any complete list of rational classes in its stable
class, `nonempty_similitudeOrdinaryPatchAt` supplies the ordinary patch. The
identity action has one-term norm. Commutativity follows from the torus
centralizer over the algebraic closure, and the geometric transporter descends
to the required topological isomorphism by `SimilitudeGeometricCentralizers`.

For the stable norm fibre, `nonempty_similitudeTwistedPatchAt` uses the Weil
unit followed by geometric extension of scalars. The cyclic generator has
trivial iterate at the given degree. Naturality moves the unit through scalar
extension, so `commute_geometric_unit_of_torus` gives commutativity upstairs.
The norm comparison supplies transport on the twisted centralizers. Reversing
the geometric conjugacy recovers the orientation in `IsSimilitudeStableNorm`.
Both patches apply wherever the shifted base point remains regular elliptic.
