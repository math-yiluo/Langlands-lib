# Transport of scalar exceptional sets to radical root hyperplanes

`KPCoverBorelSingularDomainStatement` takes the rational Borel conjugacy
isomorphisms and a nowhere dense scalar exceptional set for each scaled
positive diagonal difference \(m(\nu_i-\nu_j)\), with \(m\ne0\). It identifies
the complement of the closures of those sets in Borel coordinates with the
preimage of `rootHyperplaneFamilyComplement` for the given presentation.
The finite family uses actual radical roots with nonzero root forms.

The proof uses `kpCoverBorelRootComparison` to choose a radical root for each
pair \(i<j\) and a positive factor \(d_{ij}\) relating its root form to the
corresponding diagonal difference. A parameter with exponent \(1\) at \(i\)
and \(0\) elsewhere shows that this form is nonzero. The excluded constants
for each chosen root are the union over pairs assigned to that root of the
scalar closures multiplied by \(d_{ij}/m\). Each multiplication is a
homeomorphism of \(\mathbb C\), and the union is finite, hence closed and
nowhere dense. Membership in either exceptional family follows from membership
in the other by the root comparison and injectivity of the rescaling.
