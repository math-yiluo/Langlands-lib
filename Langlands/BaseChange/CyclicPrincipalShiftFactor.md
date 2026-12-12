# Transfer factor under the principal-unit shift

Let \(E/F\) be unramified of degree \(r\), with residue cardinalities
\(q^r\) and \(q\), respectively. Suppose that \(\gamma=\eta z\) in
\(\operatorname{GL}_n(E)\), where \(\eta\) is a base-field unit,
\(z=1+x\) has unit determinant, and \(x\) has regular restriction of
scalars. Write \(a=\operatorname{ord}_E(\det x)\), assumed nonnegative.
`CyclicPrincipalShiftFactorStatement` gives

\[
  \Delta(\gamma)\,q^{(nr-n)ra/2}=\Delta(x)
\]

for the Henniart–Herb `inductionTransferFactor`.

The proof applies `inductionTransferFactor_scalar_mul_one_add`, the
shift formula of Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires*, VII.6 in this normalization. The central
sign is \(1\) because \(\operatorname{ord}_F(\eta)=0\), and the
determinant absolute value is \(|\det x|_E=q^{-ra}\).
Thus the power of the square root of that absolute value cancels
`cyclicInducedSlopeScalingFactor`, the residue power in the scaled
order-slice trace comparison.
