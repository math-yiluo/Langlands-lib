# Casselman's nilradical quotient theorem

`Langlands.RealReductive.casselmanNilradicalQuotient` proves
`CasselmanNilradicalQuotientStatement`. Suppose the group is of inner type and
$P$ is a minimal parabolic pair with complexified nilradical $\mathfrak n_\mathbb C$.
For a nonzero finitely generated admissible $(\mathfrak g_\mathbb C,K)$-module $X$,
the quotient $X/\mathfrak n_\mathbb C X$ is finite-dimensional and nonzero.
Lean expresses nonvanishing by `X.nilradicalPower P 1 ≠ ⊤`.

The proof supplies all five inputs to `casselmanNilradicalQuotientReduction`.
Finite generation over $U(\mathfrak n_\mathbb C)$ by `osborneFiniteGeneration`
gives a finite spanning set upon passing to coinvariants. For nonvanishing,
suppose $\mathfrak n_\mathbb C X=X$. This equality passes to an irreducible
quotient. The reduction uses `algebraicSubquotientTheorem` to realize that
quotient as a subquotient of a minimal principal series and
`subquotientGlobalization` to realize it as the Harish-Chandra module of a
Hilbert representation unitary on $K$.

For the opposite chamber the spanning vectors now come from negative root
spaces. Iterating the root vector identity shifts matrix coefficient expansions
downward by sums of positive roots. The growth criterion in
`coefficientAsymptotics` gives a common upper bound on the real parts of the
exponents at a regular chamber point. After enough shifts any given exponent
lies above the shifted bound. Applying `chamberExpansionVanishing` to the
difference of the two expansions forces the polynomial at that exponent to
vanish at the compact arguments $(1,1)$. Continuity then gives zero at the
identity for every such coefficient, contradicting the squared norm of a
nonzero vector. `HilbertNilradicalVanishing` gives this argument in detail.

The finite generation and nonvanishing results are Corollary 3.7.2 and
Theorem 3.8.3 of N. R. Wallach, *Real Reductive Groups I* (1988), printed
p. 96 and pp. 98–100. The analytic argument follows W. Casselman and
D. Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations* (1982), 8.16–8.21, printed pp. 912–914.
