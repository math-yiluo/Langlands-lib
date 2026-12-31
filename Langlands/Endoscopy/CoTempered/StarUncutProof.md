# Forgetting the degree witnesses in the one-block scalar test

`starUncut` proves [StarUncutStatement](StarUncut.md). If the standard
degree of $x$ is at most $N$, every [scalar test](StarSummand.md) required
at $x$ on the original local system $L$ follows from `StarTestsAt` on
`StarBounded.cut N L`. This is a transport argument for the scalar equation
(⋆) of AGIKMS, Corollary 6.5.2, and its use in §7 (arXiv:2410.13504v3,
pp. 118–119). The restricted tests supply (⋆) and the specialized diagram.

## Lifting the inducing occurrence

Fix a one-block presentation $q$ on $B=L.\mathrm{table}\ K$, a realized
count $C$ and an inducing occurrence $d$. Apply the inverse of
`StarBounded.presentation` to $q$ to get $p$ with the same parabolic data.
The degree balance gives `residual_le p hx`, so $d$ lifts to the restricted
packet at $p.\mathrm{residual}$. By [restrictCounts and
restrictRealizes](StarBoundedProof.md) the count restricts with its
realization. The restricted correspondence takes the lift of $d$ marked
by a summand $b$ to the lift of $C.\mathrm{matchOcc}(d,b)$. Thus the test
at this lift selects a summand of exactly the required label on $B$.

## Returning the marked diagram to the original table

Unpack `StarData` and [StarKeyData](StarRealization.md). Substitute the
three equalities identifying the marked members with `StarMember.ofKey`
on the restricted table. Rebuild them on $B$ by projecting the ambient,
inducing and tempered occurrences `xa`, `xi` and `xr` with `Subtype.val`.
The tempered occurrence at the auxiliary key $\tau$ already carries its
own degree witness. The projections preserve the labels, so the same
representations, inclusion, retraction, standard module and diagram maps
apply. Projecting the two occurrence equalities of `StarAt` gives $d$ and
$C.\mathrm{matchOcc}(d,b)$ as required. The restricted operators use the
underlying inducing class, so the smoothness proof and the heterogeneous
identifications of the induction and paired operator apply unchanged.

The only scalar comparisons needed concern `StarMember.value`. The
restricted pairing at a marked occurrence is the original pairing at its
projection. For `none` both evaluate at zero, and for `some j` both
evaluate at the same generator. The indices `su` and `eτ` depend on the
ambient and tempered members respectively. After the substitutions above,
Lean splits `eτ` for the top action and both `su` and `eτ` for
[the equation](StarEquation.md). In all four combinations the equation
reduces to the given one, including the residual divisor at odd Arthur
length. The image equality, the extension of the same gamma quotient and
the equality of the two diagram paths use their original witnesses.
