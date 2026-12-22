# Removing the two singularities

`reflectionSpecialization` proves `MainDiagram.ReflectionSpecializationStatement`
for the analytic step of AGIKMS, Theorem 6.5.1, Step 4.

On the punctured imaginary axis, adjunction evaluated on $f,R_s f$ gives
preservation of the quadratic form by $R_s$ using $L_sR_s=1$. Evaluating
on $L_s g,g$ instead gives preservation by the return operator using
$R_sL_s=1$. The inducing identification in `returnOperator` has underlying
linear map the identity, so this is also the required equality for the
second family before the identification.

For each direction `specializeWeyl` uses the compact pairing to construct
inner product space cores on the two spaces at zero. Chart changes preserve
evaluations on the compact subgroup. Thus for each vector the equality of
squared norms holds frequently at parameters approaching zero, as witnessed
by the imaginary axis. `compactSpecialization` constructs the new family,
unchanged off zero, with a common denominator, compact value and holomorphic
chart coefficients. The chamber avoids zero, so its integral formula persists.
`maximalValues` converts the compact value into normalization. For the
second application, compose the slope with the inverse Levi map. The lift
product law identifies the twice-translated inducing action at zero with
the original one, giving the remaining admissibility condition.

In `specialized_pair` the two new families still satisfy both punctured
laws. Composing the second family with the identification preserves its
continued coefficients. Apply `maximalReflectionGeneral` with extra scalar
one. To fit its two representative arguments use the representative and
the identity, whose product is the required element. The result gives
bijectivity of the forward operator, both inverse laws and preservation
of the pairing at zero. The inverse laws give bijectivity of the return
operator. In the pairing identity for the forward operator substitute
$L_0g$ for the second vector and use $R_0L_0g=g$ to obtain adjunction.
