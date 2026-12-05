# Topological assembly of the Harris complex uniformization

`CMHarrisPointedPeriodComparison` is a comparison of the pointed
numerical Weil classes at the identity of `Spec ℂ` with a finite
nonempty collection of copies of the arithmetic level. It uses the
fixed extension of the distinguished embedding. The class equivalences
commute with the original transporters. Continuity concerns the forward
maps composed with the actual geometric point equivalence.

The geometric level is projective, so its space of complex points is
compact in `schemePointTopology`. The arithmetic level is Hausdorff
by `HarrisSignatureCharts.t2Space_tower`, and the finite index has
discrete topology. The forward equivalence is therefore a
homeomorphism with the exact underlying point map. Compatibility
with transporter arrows follows from the corresponding identities on
the pointed classes and the geometric point comparison.

This is the compact-to-Hausdorff step in the complex uniformization of
M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, §III.1, printed pp. 91–92 (PDF pp. 99–100).
The input stipulates the class comparison and its forward continuity,
and the construction provides the homeomorphisms and their naturality.
Literature ID `harris-taylor-2001-geometry-cohomology-simple-shimura`,
SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
