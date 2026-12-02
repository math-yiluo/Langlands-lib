# The spaced exact-stabilizer Proposition 4.8 from global premises

`Langlands.Global.Harris.Proposition48ExactStabilizerSpacedAssemblyStatement.{uF, uV}`
states an implication to the published
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. The local
fields have universe `uF`, the number fields have universe `0`, and the
representation carriers have universe `uV`. The conclusion is the
cuspidal weak induction with regular algebraicity, conjugate self-duality
and the auxiliary supercuspidal component for the spaced exact-stabilizer
datum. The hypotheses on the datum are those of the published conclusion.
[Spaced proposition](HarrisProposition48MultiplicityStatement.md)

| Premise | Source and mathematical input |
| --- | --- |
| `Harris1998Theorem12CuspidalMultiplicityStatement` | Henniart (2001), §5.5, pp. 178–179, in the construction of Harris (1998), Theorem 1.2, p. 185. It attaches a Galois representation with a common multiplicity in its Euler polynomial comparison. The geometric route uses the transfer to a unitary similitude group, occurrence in its Shimura cohomology and the comparison of the cohomological trace with the unramified factors. [Multiplicity statement](../../Galois/Harris1998MultiplicityStatement.md) |
| `CyclicStableDescentTCStatement` | Arthur–Clozel, III.6.3, pp. 216–217, with prime-degree existence from III.4.2(d), pp. 202–203. It provides a weak descent of a stable cusp and the fibre of norm-kernel twists. The tower reduction uses prime descent, the twisted cuspidal obstruction, the fibre and pair comparisons, and transitivity of weak lifting. [Descent reduction](../../Automorphic/Unramified/CyclicStableDescentReductionStatement.md) |
| `CyclicRegularInductionTCStatement` | Arthur–Clozel, III.6.2, pp. 215–216, with the prime orbit from III.4.2(e), pp. 202–203. It supplies the cusp induced from the regular orbit in the prime branch. The transfer rests on occurrence in the compared discrete distributions, the tower argument for composite degree and the Euler and norm-character comparisons. [Regular induction reduction](../../Automorphic/Unramified/CyclicRegularInductionReductionStatement.md) |
| `CyclicPrimeIsobaricBaseChangeTCStatement` | Arthur–Clozel, III.4.2(c), p. 202. The tower in the distinctness argument uses actual unitary weak lifts at each prime step. The isobaric statement rests on the existence of cuspidal lifts from the trace-formula comparison and on Euler constituent recovery for their sums. [Isobaric lifting](../../Automorphic/Unramified/CyclicPrimeIsobaricBaseChangeTCStatement.md) |
| `CyclicStrongBaseChangeSupportStatement` | Arthur–Clozel, III.5.1, pp. 212–213. It upgrades weak lifts to strong lifts. Its support formulation at nonsplit finite places uses local lifting on supercuspidal support with certification by the character identities, and its complex-place clause compares aggregate parameters. These supply the tower comparison and complex-place comparison in the induction. [Strong support and parameters](../../Automorphic/Unramified/CyclicStrongBaseChangeSupportStatement.md) |

## Mathematical origin

Harris (1998), Proposition 4.8, pp. 201–203, branches on the number of
Mackey classes. The exact stabilizer in (4.12), p. 204, separates the
terminal Hecke families in the prime-orbit branch. Henniart (2001),
§§5.9–5.12, pp. 181–182, gives the descent argument with Theorem 1.2 with
multiplicity in the singleton branch. The parameter-bearing singleton
branch and the prime-orbit argument combine by the Library's strong
induction on the normal-closure degree, including the parity adjustments
and the passage back to the original inducing character. The two
base-change premises are also those of the
[ordinary singleton assembly](HarrisProposition48MultiplicitySingletonBaseChangePremisesStatement.md).
[Spaced proof route](../../../notes/harris/proposition-48-exact-stabilizer-prime-route.md)
