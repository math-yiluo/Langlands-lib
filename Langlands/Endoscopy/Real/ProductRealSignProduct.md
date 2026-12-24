# The chamber correction as a product over coroots

`chamberFactor x` is $-1$ for $x<0$ and $1$ otherwise. This convention records strict positivity of the pairing with the **opposite** root. It also defines the factor at zero.

Fix connected real points in the sense of `IsConnectedRealPoints`, a compact Cartan and a positive system $P$. The sign `parameterSign` of `ProductRealSignedSeries` is defined using the restricted forms on the Cartan of the identity component of the norm-one group. The restrictions preserve the pairing with each root by `rootPairing_identityComponentCartanFormEquiv` and `rootPairing_zeroCartanRootRestriction`. Thus the roots counted in the chamber correction are precisely the negatives of the roots in $P$ with negative pairing. The normalized coroot evaluation has the same sign since the root has strictly positive squared length. This proves `chamberDiff`.

Negation is injective. Counting its image and expanding a constant product over the filtered set gives `parameterSign_product`. The common factor is `identityComponentCartanNumeratorSign P P hc`, the dimension sign. No regularity is needed for this computation of the defined function.

For a type C or D frame with linearly independent forms, `weightForm_coroot` and `weightForm_sign_product` express the remaining product in integral coordinates. Apply linearity to the sum defining `weightForm`, use `Frame.standardCoroots` from `ProductRealReflect` on each coordinate form, and reindex the positive roots by the frame bijection. The resulting evaluations are the entries, sums and differences specified by `corootValue` in `ProductRealCoroot`.
