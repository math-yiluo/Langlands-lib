# Proof of the neutral component criterion

`fixedTorusComponents` first treats the diagonalizable group with character
group $M$. Under a homomorphism $N\to M$, restriction of characters agrees
with the continuous map of spectra induced by $K[N]\to K[M]$. The lemma
`diagonalPoint_comap` checks this on scalars and monomials. Equality of a
point with the trivial point then gives equality of character values by
testing membership of $[m]-1$ in the evaluation kernel.

Let $T$ be the torsion submodule of $M$ over the integers. This is finite
because $M$ is finitely generated. Thus $K[T]$ is an Artinian ring with
discrete prime spectrum. The image of the identity component under restriction
to $T$ lies in the singleton consisting of the trivial point, proving
necessity.

Conversely, if the character kills $T$, its additive form descends by
`Submodule.liftQ` to $M/T$. This quotient is finitely generated and
torsion-free over the integers, hence free. The smoothness and connectedness
criterion `diagonalizableSmoothConnectedCriteria` gives connectedness of
$\operatorname{Spec} K[M/T]$. The image of this connected space contains
both the given point and the identity.

Finally apply the criterion with $M=X_I$. Surjectivity of `Coinvariants.mk`
allows every character class to be tested using a representative $x$.
Its class has finite order exactly when a positive multiple of $x$ is in
`Coinvariants.ker`. The inverse of `coinvariantDualEquiv` evaluates on this
class by evaluating the original invariant point at $x$.
