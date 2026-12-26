# Central translation on elliptic SL₂ test functions

This is a consequence of the regular transfer calculation in `CentralTranslation`,
which uses the factor in Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37 (pp. 74–75). The averaging and extension
arguments here are derived in the module.

## Action on tests

Write \(Jf(x)=f(-x)\). Multiplication by \(-I\) is a homeomorphism. Pullback
preserves compact support and local constancy. For smooth real tests, compose the
smooth extension in matrix coordinates with negation on the ambient space.
The resulting linear involutions `negTest` and `realNegTest` commute with
diagonal conjugation and real reflection respectively.

For any complex linear involution \(J\) and \(\varepsilon^2=1\),
`centralAverage` is the projection \((1+\varepsilon J)/2\). Expanding this
expression gives its eigenvalue and shows it fixes the corresponding eigenspace.
For any linear map \(T\), the image of \(f\) under \(T\) is unchanged by
projection if \(T(Jf)=\varepsilon T(f)\). The projection also preserves the
span of differences for a family of endomorphisms commuting with \(J\), since it
sends each generating difference to another such difference.

## Continuous transfer

For `realTransfer` and, in characteristic zero, `nonarchimedeanTransfer`, with
the normalization parameters fixed, the module proves

\[
 (Tf)(-z)=\kappa_{E/F}(-1)\,T(Jf)(z).
\]

Both sides are continuous. On the dense regular locus this follows from
`regularTransfer_central`, since the imaginary coordinate changes sign and
therefore stays nonzero. This determines the equality also at the two central
points. Cancelling the nonzero quadratic character gives
`hasTransferSign_iff_of_central` for these functions. Thus the condition
\((Tf)(-z)=\kappa_{E/F}(-1)\varepsilon (Tf)(z)\) is precisely the condition on
\(T(Jf)\) used by the projection argument.
