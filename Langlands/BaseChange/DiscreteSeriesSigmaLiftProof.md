# Existence of discrete-series σ-lifts

`Langlands.BaseChange.discreteSeriesSigmaLift` proves
`DiscreteSeriesSigmaLiftStatement.{u, v, uV, uW}` for independent universes of the
two local fields and the two representation spaces. It gives an irreducible
admissible σ-lift of every irreducible admissible essentially square-integrable
representation of `GL_n(F)` and proves σ-discreteness of the lift when the lower
representation is square-integrable. [Statement](DiscreteSeriesSigmaLiftStatement.md)

The proof applies `discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion`
to four theorems.

- `generalLinearDiscreteSeriesGlobalizationOfTwisted.{0, uV, 0}` supplies
  square-integrable globalization via the degree-one specialization of twisted
  globalization.
- `cuspidalCyclicBaseChangeLiftAnyDegree.{0, 0, 0}` supplies the cuspidal cyclic
  lift and its local σ-lift identity at the distinguished place.
- `ellipticDiscreteTraceSeparation.{u, u, uV, uV}` supplies finite elliptic trace
  separation over `F`.
- `genericSigmaEllipticDiscrete.{u, v, uW}` gives σ-discreteness from genericity,
  a unitary central character and a nonzero twisted trace on a σ-elliptic test.

In ranks zero and one the reduction uses the norm pullback of a determinant
character. In higher rank it globalizes the cyclic extension and the
square-integrable representation using two split auxiliary places. It transports
the distinguished component of the global cuspidal lift back to `E/F` and
undoes the globalization twist through the determinant norm. Elliptic trace
separation supplies a test with nonzero trace supported on regular elliptic norms.
Elliptic transfer and the σ-lift identity give the nonzero twisted trace required
by the generic criterion. For an essentially square-integrable representation
the reduction twists to the square-integrable case and undoes the twist upstairs
through the determinant norm. [Reduction](DiscreteSeriesSigmaLiftReduction.md)

The global construction follows Arthur–Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula*, Chapter 1, §6.3 (printed pp. 54–56),
which proves the discrete-series case of Theorem 6.2(a). The passage by twisting
to essentially square-integrable representations follows Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non
nulle*, II.4.6–II.4.7 (printed pp. 88–89).
