# Regularity of mixed level kernels

The level test spaces in Arthur, *A stable trace formula I*, §3,
pp. 38–39, motivate this construction for the comparison of characters
in §6, pp. 88–89, (6.6). The mixed family uses Schwartz–Bruhat functions
at finite places and smooth compactly supported functions with finite
right compact types at infinite places. The middle kernel may be any
continuous compactly supported function on the level domain.

`KernelRank.rightSpace_pullback` proves that for a continuous homomorphism
\(e:T\to X\) from a finite-dimensional real Lie group to a group with a
real reductive realization, \(t\mapsto f(e(t)x)\) is smooth for each
\(f\) in `rightSpace` and \(x\in X\). Compose \(e\) with the realization
in the units of a finite-dimensional algebra. `finiteDimensionalUnitHomSmooth`
gives smoothness there. Passing to the image with its exponential charts
and then applying the inverse range equivalence proves smoothness into
\(X\). Right translation and composition with \(f\) finish the argument.

`archEvaluation` evaluates an infinite adelic point at a single infinite
place by inclusion into the adelic group. `mixed_arch` applies the
pullback result there, multiplies the smooth factors and uses the
equivalence with plot smoothness. `mixed_regular` combines
`infinite_regular` with the uniform finite invariance of `mixed_finite`.

`mixed_realization` applies `Factors.of_regular`. It requires a smooth
connected reductive group scheme, a level containing every infinite place,
local real reductive realizations whose maximal compact subgroups contain
the projections of the specified infinite compact, and compact open
subgroups at the finite places. The global central measure must be Haar,
the global domain closed, and the level group measure invariant under
inversion. Admissibility for the indicated subgroup of the level domain
is assumed for every level unitary class with the given central character.
Under these hypotheses the lifting property in `Factors.Realization` is
proved for all the mixed kernels. Character matching is a separate input
to applications of this construction.
