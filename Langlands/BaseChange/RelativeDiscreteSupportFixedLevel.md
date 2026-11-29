# Fixed-level orbit finiteness for one cuspidal refinement

Let \(E/F\) be cyclic with generator \(\sigma\), where \(E\) is a finite
extension of \(\mathbf Q_p\) with supplied local-field topological data
and its \(F\)-module topology. Fix a positive-rank standard Levi product,
a block refinement, and a compact open subgroup of the coarse Levi.
`RelativeDiscreteSupportFixedLevelStatement` concerns irreducible
admissible σ-stable representations with a nonzero fixed vector at
that subgroup. Each is assumed to occur as a subquotient of an
unnormalized relative irreducible cuspidal induction on the refinement.
Suppose the same induction also admits an external tensor of smooth
irreducibles as a subquotient, and that every tuple of exact supports
of its lifted factors admits in each block a representative whose
invariant unramified twist is σ-discrete. The statement covers all
such visible representations by finitely many invariant unramified
twist orbits whose chosen representatives are visible and σ-stable.
The base-field, extension-field and complex carrier universes are
independent.

`relativeCuspidalFixedLevel` expresses the common induction as an external
tensor of normalized block products and detects fixed vectors at uniform
levels in the supercuspidal factors. The actual subquotient comparison in
each block computes both constituents' exact supports from the same fine
factors, lifted to the classification universe. Applying
`sigmaDiscreteSupportTwistCover` in each block gives finitely many tuples of
support multisets up to determinant twist. `leviExactSupportTwistFiniteness`
then gives a finite orbit cover over those tuples. For each occupied label
of the cover the proof chooses a visible stable representative in the
original carrier universe. The ratio of two invariant unramified characters
relates representations with the same label.

This is the finite-cover argument of Rogawski, *Trace Paley–Wiener
theorem in the twisted case* (1988), §10, Proposition 10.1 and its
proof (printed pp. 224, 228), for one refinement. The exact-support
premise lets the discrete factor argument and the fixed-level
calculation be applied separately.
