# The finite étale cover by reductions

In the notation of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.8.2 and 4.9.1–4.9.3, forgetting a trivialization after extension of
the structure group relates two kernels. One classifies reductions of
the trivial target torsor. The other is the ordinary group kernel on
fppf sheaves of isomorphism classes. The ambiguity in a trivialization
comes from sections of the target group.

`PicardReductionCoverStatement` isolates this step for a homomorphism
\(j:J\to K\) of smooth affine commutative groups over a scheme \(X\)
over an algebraically closed field. Assume `HasLocallyConstantSections X K`.
For every parameter scheme \(T\) and section of \(K\) on the family
\(X_T\), the arrows to \(T\) along which the section is pulled back from
the ground field form an fppf covering sieve. The definition quantifies
over all sieves containing these arrows. In the normalized cameral
application this is the local constancy expected from a finite étale
fixed group representing global sections.

Given smooth unframed models for \(J\) and \(K\), the conclusion is
`FiniteEtalePicardReduction j P Q`. For any compatible extension map and
any group representing reductions, a homomorphism to the ordinary kernel
that agrees with forgetting on all tests is finite, étale and surjective.
The statement is conditional on the models and the local constancy of
the target sections. It does not assume a dimension bound for either kernel.
