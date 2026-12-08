# Splitting of constant terms of Eisenstein series at imaginary parameters

`Langlands.Global.eisensteinConstantTermParts` proves
`Langlands.Global.EisensteinConstantTermPartsStatement`. For an admissible imaginary parameter
and a standard parabolic \(Q\), the theorem gives the splitting of the constant term into the
automorphic main sum \(M_Q\) of relative Eisenstein series and the automorphic remainder
\(\mathcal E_Q\). For all standard \(R \subseteq Q\) it gives polynomial-orbit expansions along
\(R\), the Bruhat labels of the remainder, and the uniform bounds on the degree, multiplicity,
real parts and norm of the normalized exponents.
[Statement](AdelicEisensteinConstantTermPartsStatement.md)

The Lean proof applies `eisensteinConstantTermPartsReduction` to seven theorems. Relative
continuation supplies the main sum on the imaginary axis. Automorphy of the Eisenstein
family and `constantTermAutomorphy` give automorphy of the full constant term, so the
remainder is automorphic by subtraction. The regular expansion supplies finitely many
affine Bruhat labels for each of the two parts along \(R\). Constant-term meromorphy and
polynomial-orbit specialization carry those labels, with their degree budget, to the
admissible imaginary parameter. The reduction uses `automorphicExponentDecomposition`
to obtain the initial finite decomposition required for this specialization.
[Reduction](AdelicEisensteinConstantTermPartsReduction.md)

The real-part theorem for Bruhat labels applies Lapid's Lemma 6 to place the real
parts in the closed negative cone and to exclude zero for the remainder. The slope
contraction in a fixed Hermitian norm bounds each normalized exponent by the norm of
the parameter plus the norm of a fixed offset. The reduction takes a common bound for
the degree budgets and the offset norms, and unions the finite real-part sets over the
finitely many standard pairs \(R \subseteq Q\).
[Premise statements](AdelicEisensteinConstantTermPartsPremises.md)

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
Clay Math. Proc. 13 (2011), pp. 309–331. The regular constant-term expansion is Proposition 4
on p. 321. The splitting, labels and sign assertion are (12), (13) and Lemma 6 on p. 322.
The uniform bounds are Corollary 2 on p. 323.
