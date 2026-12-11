# Regular count comparison from Hasse multiplicities and local models

`CMHarrisKottwitzRegularCountTestComparisonFromInputsStatement` gives
`CMHarrisKottwitzRegularCountTestComparisonStatement` from two inputs.
The relative Hasse multiplicity is constant within each regular rational
stable class. The ordinary and twisted centralizers in each indicated
unramified local matching fibre have models that are étale inner forms
of one quasi-split group.

The proof uses the regular rational centralizer torus to identify the
cardinality of its ordinary adelic fibre with its relative Hasse
multiplicity. Stable constancy identifies that cardinality with the
multiplicity of the reference. This supplies the input to
`harrisKottwitzRegularGeometricSide_of_card`, which uses
`nonempty_regularAdelicLift` and the compact real slice covolume
factorization.

The theorem `regularCountTestComparisonReduction` then gives finite
support of the count summands and equality with the regular Lefschetz
geometric sum. It uses `regularRealEllipticity` to compare the
ellipticity criteria, `commutativeCentralizerSign` for the unit signs,
and `extensionHaarRightInvariant` for the extension Haar measure. The
local models in the second input apply to the prescribed test datum
at the conjugated reflex embedding.

The proof combines the regrouping and orbital comparisons of Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. **5** (1992), equations (19.2)–(19.5), pp. 441–442, and
*On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. **108** (1992), §§3–5, pp. 658–663.
