# Reduction to the dual Frobenius quotient

For a Dieudonné module $M$ over $W=W(k)$, `cotangentReduction` reduces an integral functional $l$ modulo $p$ and factors it through $M/FM$ when $l(FM)\subset pW$. This is the dual of the quotient appearing in `DieudonneRealization.CompatibleWithCotangent`.

The $k$-action on the quotient is induced by the constant coefficient map on Witt vectors. This proves linearity over $k$ after factoring through the quotient as a $W$-linear map. To lift a functional on $M/FM$, choose Witt lifts of its values on the images of a basis of $M$. Expansion in the basis proves the lift has the prescribed reduction, which in particular vanishes on $FM$.

The reduction is zero precisely when every value of $l$ is divisible by $p$, by the kernel description of `WittVector.constantCoeff`. Its compatibility with precomposition by integral maps inducing specified maps on $M/FM$ follows by evaluation on quotient representatives.
