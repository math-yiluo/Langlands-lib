# Gram normalization of additive Haar on finite adelic vector spaces

A full integral lattice in a finite-dimensional rational vector space \(V\)
has compact open closure in \(\mathbb A_f\otimes_{\mathbb Q}V\). In the
coordinates of any integral basis, the closure is the box of integral finite
adeles. The relative index of two nested lattices equals the relative index of
their closures. Each coset of the smaller completed lattice meets the larger
rational lattice by density and openness, and the intersection of the smaller
completion with diagonal rational points is the original lattice.

For a rational bilinear form \(D\), `adelicGramWeight` is the absolute Gram
determinant in an integral basis of the lattice. Under a nested inclusion it
scales by the square of the relative index, by the change-of-basis formula for
Gram matrices and the determinant formula for the lattice index. The lattice
volume under additive Haar scales by the inverse of that index. Passing through
the sum of two lattices proves that the squared volume times the Gram weight is
independent of the lattice and its basis.

For nondegenerate \(D\), the theorem
`exists_addHaar_completedIntegralLattice_sq_mul_gramWeight_eq_one` constructs
an additive Haar measure having reciprocal square-root Gram volume on every
completed full lattice. It starts with the Haar measure giving one compact open
lattice mass one and scales it by the reciprocal square root of that lattice's
Gram weight. The lattice-independence identity extends the normalization to
all other lattices.
