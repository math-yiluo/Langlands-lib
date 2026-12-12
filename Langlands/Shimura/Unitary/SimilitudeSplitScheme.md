# Similitudes of a pair of exchanged algebras

Let \(A\) and \(B\) be algebras over a commutative ring \(R\). Suppose an \(R\)-linear anti-involution of \(A \times B\) sends the central idempotent \((1,0)\) to \((0,1)\). Given finite \(R\)-bases of \(A \times B\) and \(A\), `Langlands.Shimura.AlgebraInvolution.SchemeModel.exchangeIso` identifies the affine similitude group scheme with the product of the unit group scheme of \(A\) and \(\mathbb G_m\).

On a test scheme \(T\), tensoring with its relative global sections \(S=\Gamma(T,\mathcal O_T)\) gives the two summands \(S\otimes_R A\) and \(S\otimes_R B\). The first unit and the multiplier determine a similitude. If \(x\) is the lift of the first unit to the first summand, its second component is obtained by applying the involution to the lift of the first unit's inverse and multiplying by the multiplier. This is the algebraic equivalence `CentralExchangeSplitting.similitudesEquiv`. The split point formula records the projection onto \(S\otimes_R A\) and the original multiplier.

The projection and multiplier commute with restriction of global sections. The two point models therefore give the isomorphism by `GroupScheme.isoOfPointModels`. This construction derives the scheme comparison from the exchanged-idempotent calculation and the point descriptions of `FiniteFreeAlgebraUnits.groupScheme` and `Gm`.
