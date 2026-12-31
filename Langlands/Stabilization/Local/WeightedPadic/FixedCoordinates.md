# Finite-dimensional fixed sections

`FixedBlock.space` is the space of sections fixed on the right by an open
subgroup. `FixedBlock.finite_space` uses the compact-picture evaluation
argument for admissibility, as in `TwistedInductionProof`, at zero twist.
A finite family of right cosets covers the compact subgroup. At each
representative \(x\) there is an open subgroup of the Levi on which the
inducing factor is one and whose conjugate by \(x^{-1}\) lies in the level.
Indeed the phase at zero twist is one, the positive root factor is locally
constant, and the level is open. Covariance therefore puts each value in
a finite-dimensional fixed space by admissibility. The evaluation map into
the product of these spaces is injective by level invariance on the compact
subgroup and the Iwasawa factorization on the whole group.

`FixedBlock.exists_euclidean` chooses a basis to give coordinates of the form
\(\mathbb C^n\) with the Euclidean norm. This works also for a zero space and
keeps the coordinate universe independent of the inducing representation.

`FlatLevel.of_le_compact` observes that if any level is flat, all levels
inside the compact subgroup are flat. In a decomposition of \(kn\), regard
\(kn\) itself as the compact argument and use the identity in the known flat
level.
