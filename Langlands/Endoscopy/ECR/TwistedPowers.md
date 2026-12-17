# Iterating the twisted derivative on finite characters

Fix a Haar measure on each general linear group over the given $p$-adic
field, including the group of rank zero. `SymmetricBlocks.Characters`
assigns to rank $n$ the complex span of the irreducible twisted characters
with the pinned twist. `inclusion` embeds that space into the direct sum
across ranks.

For an irreducible admissible test representation of positive rank $d$,
`step` is `finiteDerivative` from rank $d+m+d$ to rank $m$.
`totalDerivative` assembles these maps on the direct sum and gives zero
on each rank below $2d$. `higherDerivative k m n` reads the rank $m$
component of its $k$-th power divided by $k!$ on inputs of rank $n$.
This is the complex character version of the twisted derivative convention
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3.

`higherDerivative_inclusion` identifies this component with the entire
divided power if $n=m+2dk$. `higherDerivative_zero` gives zero at every
other target rank. `totalDerivative_eventually_zero` gives eventual
vanishing on each vector, by the finite support bound in `GradedDerivative`.
For a finite-length smooth representation with a twisting involution,
`step_character` computes the result as the selected distribution on the
actual Jacquet module using any Haar measure on its Levi. This follows from
`finiteDerivative_independent` and `finiteDerivative_character`.
`higherDerivative_one` uses injectivity of the target inclusion and
$1!=1$ to recover that formula from the divided powers.
