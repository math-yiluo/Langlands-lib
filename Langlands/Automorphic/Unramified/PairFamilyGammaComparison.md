# Comparing the functional equations of two twisted pair families

`sphericalPairRankFamilyMatching_twist`, in the namespace
`Langlands.Global.CuspidalPairFunctionalEquation`, compares ordinary and dual
pair L-factors at a finite place. The extension is unramified there, the
constituent pairs on both sides are spherical, and the initial determinant
twists downstairs are unramified. The ranks may vary within either family.
Assuming the two matching identities before a common twist, the theorem
proves that they hold after twisting downstairs by a Hecke character and
upstairs by its norm pullback.

For an unramified common twist, write its value at a uniformizer as \(q^{-c}\).
The value of its norm pullback at a place of residue degree \(f\) is
\(q^{-fc}\), so all the ordinary L-factors shift from \(s\) to \(s+c\)
and all the dual factors shift from \(s\) to \(s-c\). Downstairs the spectral
parameter of the product of the initial twist and the common twist is the sum
of their parameters. The two matching identities follow by evaluating the
original identities at the shifted arguments. For a ramified common twist,
the initial unramified twists leave its restriction to units unchanged.
Surjectivity of the unramified norm on units preserves ramification upstairs.
The spherical ramified-twist formulas then give L-factors equal to one on
both sides.

The local formulas come from `spherical_factors_of_unramified_twist`,
`spherical_factors_of_ramified_twist` and
`comp_ideleClassNorm_finiteUniformizerValue`. In
`exists_pairFamilyTwistedMatching`, the finite complement of the spherical
matching and the finite ramification loci of the initial characters give one
exceptional set that works for every auxiliary twist.

`exists_pairFamilyTwistDepth` bounds the necessary ramification at a finite
base place. Its bound is the sum of the lower thresholds and initial
conductors and the upper thresholds pulled back by
`weakInductionNormTwistDepth`. Nontriviality on principal units at that
depth puts the auxiliary conductor strictly above each initial conductor.
The conductor of the product with an initial character is then the
auxiliary conductor by
`DeligneHenniart.multiplicativeConductor_mul_of_lt`. The bound also suffices
after norm pullback to every upper place above the base place.
`cuspidalPairRamifiedGammaOrder` gives order zero for all these gamma factors.

`exists_pairFamilyComparisonInputs` starts with a fixed auxiliary
character trivial at infinity. Its products with the initial characters and
its norm pullback also have trivial archimedean component. Enlarge the base
exceptional set by the lower engine bounds and the restrictions of the
upper engine bounds. The products of the lower Euler data use
`finiteEulerData_product_holds` with a common right half-plane. The grouped
upper Euler data come from `numberFieldEquationGrouping`. Matching away
from the enlarged set supplies the last part of `ComparisonInputs`.
Admissibility of the constituent data gives nonzero meromorphic gamma germs
at the exceptional places.

`pairFamilyFiniteGammaOrderMatch` compares the two product gamma orders at a
finite place. When both L-factors match, multiplying each gamma function by
the other side's epsilon factor gives the same function in both cases.
The epsilon factors are finite products of analytic, nonvanishing
monomials and contribute order zero. When the constituent gamma orders all
vanish, additivity of order in finite meromorphic products gives zero on
each side.

These are the finite-place steps in the auxiliary twisting argument of
G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and
§§8.14–8.16, printed pp. 179–183. The formulas and functional equations
above apply that method to two finite families with ranks depending on the
indices. The retained source is `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
