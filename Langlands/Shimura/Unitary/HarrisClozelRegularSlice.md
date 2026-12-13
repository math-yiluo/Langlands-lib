# Local coordinates at a regular matrix

These are auxiliary matrix arguments for the local transfer in Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Lemme 4.10, p. 128.
They give a choice of section suited to comparing the two group actions.
Write $G=\mathrm{GL}_n(E)$ and $b(x)$ for the nonleading characteristic
coefficients of $x$.

## Commuting conjugates

For a regular semisimple $a$, `regularMatrixCentralizerAlgebra` identifies
the matrix commutant with $C=E[X]/(\chi_a)$ by evaluation. In particular
its elements commute (`comm`). A commuting matrix with characteristic
polynomial $\chi_a$ comes from the image of $X$ under an endomorphism of
$C$, by Cayley–Hamilton. The finite étale algebra $C$ is reduced and
Artinian, so it is a finite product of fields. An endomorphism is determined
by its compositions with the projections, each with finitely many choices.
Thus the commuting matrices with these coefficients form a finite set.
Continuity and separation now give `small_conj`. For $g$ sufficiently
near $1$, if $g^{-1}ag$ commutes with $a$ then it equals $a$.

## Sections and small conjugators

`near_conj` concerns two families converging to the same regular semisimple
$a$ over a nonarchimedean local field. If their coefficients eventually
agree, one can conjugate the first to the second eventually by a family
converging to $1$. A cyclic vector at $a$ permits application of
`exists_tendsto_twistedConjugator` with the identity automorphism and
exponent one, where the cyclic norm is just the original matrix.

In characteristic zero, `perturb` uses `regularCoefficientSlice` with
exponent two. Locally at $b(a)$ it supplies a continuous choice $t(b)$
commuting with $a$, with $t(b(a))=1$, such that $a t(b)^2$ is regular
semisimple with coefficients $b$. The choice is extended by $1$ off the
open domain, and the assertions only concern a neighborhood of $b(a)$.

Independently, squaring on the full matrix space has strict derivative
$h\mapsto 2h$ at $1$. This is invertible even in residue characteristic
two. The inverse function theorem on the complete matrix space gives a
local inverse. `near_root` lifts square roots to units for families tending
to $1$, and `root_unique` gives eventual equality of two families tending
to $1$ when their squares agree. These conclusions use no global choice
of a continuous square root.
