# Specializing classical frames by reflected adjunction

This is a sufficient criterion for the nonarchimedean comparison in AGIKMS v3,
Theorem 1.8.1 and §§1.7, 2.1–2.3. It concerns one complex line, with the
same direction in the unramified inducing twist and the evaluations of the
classical normalizing factors. The original lift is retained even when the
ambient group is disconnected.

AGIKMS §1.7, p. 25 cites Arthur, Proposition 2.3.1 and Mok, Proposition
3.3.1 for regularity. Arthur (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10)
gives the same-Levi normalization and the normalized multiplicativity
and adjoint laws under his hypotheses. The two unnormalized analytic
relations below are separate assumptions. The direct-sum decomposition
in AGIKMS §2.3 is relevant to inversion coefficients and cannot justify
a nontrivial step followed by its reverse.

## Inputs and specialization

`PairAssembly.WeylWeights.ReflectedLine` fixes compact height data for each
parabolic of the frame with the given Levi. It assumes meromorphic continuation
of the unnormalized entries, the generic Plancherel product with the stated
normalizer, and injective linear maps of compact pictures to inner product
spaces. For each ordered pair one tests adjunction at $z$ and $-\bar z$ on a
set accumulating at a finite point. The point can depend on the pair. The
weight hypotheses require a real direction, negation of separating weights
and the Euler and epsilon modulus comparisons of `ReflectedPair`.

`ReflectedLine.exists_value` constructs a normalized specialization for all
these parabolics at once. The proof uses meromorphicity of the rank-one
products, equality of opposite moduli on the imaginary axis, and reflected
continuation of the adjoint tests. The Plancherel identity gives bounded
tests there. Removability for finite expansions in flat sections gives the
normalized value, using the height data for regularity of the group action.
This allows singular individual factors at zero. `twists_zero` identifies
the inducing representation at zero with the given representation.

## Whittaker equations

`ReflectedLine.ordinary` uses the product of inversion coefficients on a set
accumulating in the Jacquet continuation domain. It gives the Whittaker
equation at zero for the original ambient normalized operator, including the
classical arrow factor. `ReflectedLine.projected` takes a projected Jacquet
line and the subgroup identities on a common accumulating locus where the
original unnormalized entry realizes its integral. It retains the quotient
measure comparisons, closed Levi hypothesis and compact representatives.
It gives the exceptional equation with left translation by $\epsilon$ on
the source and the exact alignment on the target.

For the latter proof, `Conjugator.hasFlatExtensions` extends the inverse
translate of each source section and translates the family forward.
`Conjugator.residualTarget_extensions` starts at the original pullback
parabolic, translates by the original lift and undoes the target alignment.
The exact product has trivial correction on inducing vectors. Thus neither
a separate residual continuation nor additional flat extension hypotheses
are needed. The geometric, local-factor, analytic and coefficient inputs
remain hypotheses. The module does not establish those inputs for all
generic tempered data or prove the global comparison of §2.6.
