# Convergence at the two changes of flag

`BlockOrders.DiagonalChange` packages the coordinate tests that allow
one to apply Waldspurger, Proposition IV.2.1, at the block orders used in
AGIKMS, Theorem 6.5.1, Steps 1 and 2. This is a derived criterion for the
rational point group of a connected reductive group over a nonarchimedean
local field.

The matrix realization restricts to diagonal characters on the split
component of the given common Levi. Its two cocharacters have coordinates
minus the two flag orders. The allowed orders are `sorted` to `middle`
with the prescribed bounds on the wing, or `middle` to `bottom`. A
`BlockBasis` supplies the signed coordinate description of the Weyl form.
For each coordinate the twist is tested on the specified cocharacter at a
uniformizer. Its absolute value must equal $q^{-m_i b_i}$, where $q$ is the
residue cardinality, $m_i$ is the nonzero scale of the block and $b_i$ is
the real exponent.

`DiagonalChange.converges` uses the root presentations, the indicated
opposite parabolic of the target, geometric radicals, the same Levi and the
semidirect decompositions on points. It assumes a compact open subgroup
at a special vertex with the required Iwasawa decomposition and Levi trace,
a closed matrix realization, compatible Haar and quotient measures and an
admissible finite length inducing representation with tempered coefficient
bounds for these choices. `strict_weyl_region` places the twist in the
strict region for the Weyl-induced form. `Plancherel.temperedIntertwining`
then gives the squared modulus equality and full domain for the twisted
representation with the specified measure. This argument requires no
continuation to the marked exponent. The coordinate data, geometric
identifications and tempered coefficient bounds remain hypotheses.
