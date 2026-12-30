# The induced unit forms along a common sequence

This is a derived version of the deformation argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.1, pp. 276–278,
and II.4.6–8, pp. 306–309. The comparison of constants uses one sequence
on the source torus. Recording the whole polynomial as a linear function of
the distribution is a consequence of this method.

## Construction of the sequence

Suppose that the source roots have `SmallRootCoordinates` and there are
fewer than $p$ distinct roots, where $p$ is prime and $p>5$. Write the
roots in the independent family $\Delta_j$. Each coefficient vector gives
a nonzero homomorphism from $\mathbb Z^r$ to $\mathbb F_p$ by dot product,
since some coefficient has absolute value between one and six. Choose $u$
outside all the kernels by `LeviRootCoordinates.exists_avoid_kernels`.
Extend the assignment $\Delta_j\mapsto u_j$ to a rational linear form on
the coordinate space. Clearing its denominators gives an integral vector
$w$ and one nonzero multiplier $d$ such that every root evaluates on $w$
to $d$ times an integer prime to $p$. This proves
`SmallRootCoordinates.exists_logLine`, including the empty arrangement.

For `InducedShifts`, the cardinality bound follows because the source
family is the image of a finite root set with zero removed. That set has
cardinality at most the dimension bound, which is smaller than the residue
characteristic. `exists_shiftArc` uses the resulting line and the sequence
construction of `LogLine.exists_shiftArc`.

## Two linear maps and their comparison

For the stable geometric subspace $V$ defined by `classFilter H.q`,
`shiftedEndoscopic` applies the induced sum of stable unit forms to the
translate of $\delta$ by the image of $a$ under `torusMap U.D`.
`shiftedTransferred` first applies the transpose of test transfer, then the
ordinary translation by $a$, then the ordinary unit form. These maps use the
same tests and normalizations as `H.endoscopicUnit` and `H.transferredUnit`.

`ShiftArc.Recovers` says that a linear map $P:V\to\mathbb C[X]$ satisfies
both $P(\delta)(0)=c(\delta)$ and

$$
f(a_n)(\delta)-P(\delta)(n)\longrightarrow 0
$$

for every $\delta$. Here $c$ is the unshifted form and $f$ its family of
shifts. The sequence works for all distributions. No uniform rate in
$\delta$ is asserted. `exists_recovers` first chooses the polynomials
separately from the expansions. Adding errors and scaling them give the
corresponding approximations for sums and scalar multiples. Uniqueness
proves linearity without choosing linear germ representatives.

In characteristic zero with residue characteristic greater than five,
`unitExpansions` and `recoverUnits` use the data of `InducedShifts`.
Geometric transfer and the finite orbit support theorem put the ordinary
input in the span covered by weighted descent. On the stable side the same
support theorem supplies the input to auxiliary lifting. `weightedShift`
gives the expansions and `twistPullback` brings the endoscopic one to the
source torus with its original constant. This step requires neither the
regular identity nor `H.Germs`.

Assume now `H.Germs` and equality of the original sums at every ambient
strongly regular index. `generic_eq` uses the induced comparison and
semisimple class transport. A sufficiently small shift off the root walls
puts the stable input in the equisingular sum and commutes with transposed
transfer. `GermSupports.eq_of_regular` identifies the values there. Along
the sequence this equality holds eventually for each $\delta$. Uniqueness
therefore identifies the two linear maps into polynomials
(`common_of_regular`). Conversely one common map gives equality at zero,
which restricts to the original sums by `InducedClasses.regular_of_eq`.
This proves `common_iff_regular` under the stated shift and germ hypotheses.
The argument does not construct the orbital charts or verify those
hypotheses for arbitrary geometric input.
