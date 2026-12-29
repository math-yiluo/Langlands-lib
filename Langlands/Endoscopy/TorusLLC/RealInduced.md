# Reciprocity on induced real tori

Let \(E\) be a finite subextension of the chosen algebraic closure
\(\Omega\) of \(\mathbb R\) and \(T=\operatorname{Res}_{E/\mathbb R}\mathbb G_m\).
Write \(\nu\) for `identityCocharacter E` and \(\chi\) for the corresponding
projection `identityCharacter E`.

`realInducedUnit` identifies a real point with its unit in \(E\) and
embeds this unit into \(\mathbb C\). Equivalently, it evaluates \(\chi\)
after extending the real point to \(\Omega\), then applies `realComplexUnits`.
This follows from `identityCharacter_extend` by comparison of the affine
point and section descriptions of base change and character evaluation.
The resulting homomorphism is injective.

Let \(\sigma\) denote complex conjugation. The pairing of \(\chi\) with
\(\nu\) is one. Its pairing with \(\sigma\nu\) is zero if \(E=\Omega\)
and one if \(E=\mathbb R\), as conjugation moves the distinguished
embedding precisely in the first case. These are all the cases by
`realSubextension_dichotomy`. The norm of \(\nu(v)\) therefore has
complex coordinate \(u\) or \(u\bar u\), respectively, where \(u\) is
the complex unit corresponding to \(v\). Over the base subfield, \(\nu\)
is fixed and its sign point has coordinate \(-1\).

`realInducedPoint` transports `realReciprocity` to \(T(\mathbb R)\).
The preceding coordinate tests identify its value at a complex unit
with the norm point. If \(j\) belongs to the Weil subgroup, then the
subfield is the base field and its value at \(j\) is the sign point.
`realCorrespondence_norm` and `realCorrespondence_sign` now give the
desired cocycle evaluation on these generators. For \(uj\) the cocycle
identity gives the product because \(u\) projects trivially.
`real_isInducedNormalized` concludes the restriction and identity
embedding formula for all such \(E\).
