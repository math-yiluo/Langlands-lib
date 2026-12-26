# Local auxiliary transfer for every continuous quadratic Weil cocycle

Fix the nonsplit quadratic algebra $E=F[\sqrt d]$ over the reals or a
p-adic field. For a continuous auxiliary cocycle $r$ of the relative Weil
extension, put $\rho=\eta^{-1}$, where $\eta$ is the first dual coordinate
of $r$ on $E^\times$. The linear maps `realWeilAuxiliaryTransfer` and
`padicWeilAuxiliaryTransfer` use this twist in `realAuxiliaryTransfer` and
`padicAuxiliaryTransfer`. Continuity of $\rho$ gives the required smoothness
in the real case and local constancy in the p-adic case. The target spaces
are `realAuxiliaryTests` and `auxiliaryTests` for this twist.

Use any non-norm for the Weil extension, continuous χ-data, a scale of the
a-data and a pinning parameter. The two rational orbits may be indexed
using a second non-norm. Assume their quotient measures are compatible
with the group Haar measure and the chosen torus measure. Use the real
absolute value and `realLambda` or the residue-normalized absolute value
and `padicLambda`, respectively.

For every group test $f$ and auxiliary test $A$, the regular identities
`TransfersWeilAuxiliary` hold if and only if $A$ is the image of $f$ under
the indicated linear map. These are the identities for the factor of
`QuadraticAuxiliaryTransfer`, using the inverse first coordinate from the
comparison of sections for $\Delta_{\mathrm{III}_2}$ as in the specialization
of Langlands and Shelstad, *On the definition of transfer factors*, §§1.1
and 3.5. The two proofs pass through `transfersWeilAuxiliary_iff` and apply
the auxiliary transfer characterization in `RealComparison` or
`PadicComparison` with the inverse restriction of $\chi$.

If the torus measure is Haar, then $A$ satisfies these identities for
some group test exactly when

$$
 A(y^{-1})\rho(y)^2=A(y)\qquad (y\in E^\times).
$$

The proof substitutes the preceding equivalence into the range theorems
for the respective auxiliary transfer maps.
