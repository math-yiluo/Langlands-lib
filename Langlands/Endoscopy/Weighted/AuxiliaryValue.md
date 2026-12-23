# Rational invariant coordinates at a split auxiliary place

Let \(C\) be a Levi quotient chart for a root subset \(S\) of \(D\)
with Levi root datum \(P\). Take a coefficient field \(k\), a finite
residue field \(K\) over \(k\), and a finite extension \(L/K\) in a
compatible tower. `C.AuxiliaryValue k K L` records the following data
for the prescribed value of HD §16.6.2.

* A \(K\)-point of the invariant quotient over \(k\).
* A lift \(X\) in ambient character coordinates over \(L\), nonzero on
  every ambient root, whose image under \(C\) gives that point over \(L\).
* An element \(w\) of the reflection group of \(S\) with only central
  fixed cocharacters, satisfying \(\mathrm{Frob}_{L/K}X=wX\).

The image condition holds on the entire invariant algebra, so one may
evaluate any chosen basic invariants at the resulting point. For finite
root index of \(P\), `AuxiliaryValue.discriminant` proves its discriminant
is nonzero by evaluating upstairs as a product of root values.

`exists_value_of_frobenius` proves descent of the point for any such
Frobenius equation, independently of ellipticity. On the linear
generators, applying Frobenius to the lift agrees with evaluation at
\(wX\). On invariants this agrees with evaluation at \(X\) by
`LeviQuotientChart.point_eq`. Since Frobenius generates the Galois
group, all values are in the image of \(K\). Restriction to this image
and the inverse of its identification with \(K\) give a \(k\)-algebra
homomorphism.

Assume the ambient Weyl order is invertible in \(k\) and \(|K|\)
exceeds the number of ambient roots. If the order of the reflection
group of \(S\) divides \([L:K]\), `AuxiliaryValue.nonempty` takes
`exists_leviElliptic` and applies `exists_regular_frobenius` to this
element, then descends the invariant point as above.
`AuxiliaryValue.exists_extension` uses `FiniteField.Extension` to
realize equality in the degree condition.
