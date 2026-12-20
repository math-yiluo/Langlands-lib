# Regular Lie distributions over the target field

`LaurentDistributionTransferStatement` specializes the simultaneous
comparison to the regular Lie identity used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, VII.9.2, p. 924.
The direction of transposition and the center coefficient follow III.6.4,
p. 384, especially (2), after fixing coordinates on the measure lines.

Start with unramified stable Lie families `X` and `Y` over a local field
`F` of characteristic zero, in an invariant frame and its image. The
simple coroot matching specifies a standard Levi pair. In particular it
provides the span hypothesis needed to construct the invariant directions.
The residual characteristic must exceed both `pairedPrimeBound ψ` and
the order of the common splitting quotient. Assume the geometric inputs
for each row of both diagrams over Laurent series over the residue field,
the individual comparison statements, and `PairedLocalIdentity` for
families on those two diagrams over that Laurent series field.

The conclusions give a clearing of the simple scales, the equality of
$n^{-a_{M_2}} |\ker \widehat j_n|$ with the fixed lattice coefficient for
every clearing, and a correspondence `j` of all regular parameters induced
by toral transport. There are choices of measures on the two target
families giving paired measures along the graph and the regular identity
everywhere.

For the distribution assertion, `D` and `E` are orbital test families.
The indices `ι` and `κ` assign stable orbital generators to ambient regular
parameters. Assume that these generators detect the respective test
quotients and that each test on either side has a matching test on the
other side, with the same values at corresponding generators. There is a
unique linear equivalence `T` from the second test quotient to the first
whose transpose carries each first generator to its partner. For any set
$U$ of first parameters this transpose maps the regular span over $U$ onto
the regular span over $j(U)$.

Use the **original** measures of `X` and `Y` on $U$, assuming `PairedAt`
there. Suppose the linear forms $S,S'$ have the indicated stable values on
these generators. For any distribution $\delta$ in the first regular span,

$$ S(\delta) = n^{-a_{M_2}} |\ker \widehat j_n|\, S'(T^*\delta). $$

The transfer of values uses `PairedLaurentTransferStatement`. The quotient
map comes from identifying the two spaces of orbital functions on the
regular parameters. Matching of tests, their detection property, and
the geometric interpretation of the two forms are inputs. This assertion
covers the regular Lie step in VII.9.2 and makes no claim about passage
through the exponential map or extension to singular support.
