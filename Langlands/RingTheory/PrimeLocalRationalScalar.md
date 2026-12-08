# Prime-local scalars from rational numbers integral at a prime

A rational number of nonnegative valuation at a prime \(p\) has reduced
denominator prime to \(p\). The numerator and denominator of the reduced
fraction are coprime. If the denominator had positive valuation, the numerator
would have valuation zero and their difference would be negative.

`PrimeLocalIntegers.ofRat` uses the reduced fraction to lift the rational
number to \(\mathbb Z_{(p)}\). It maps back to that number under the rational
inclusion. `PrimeLocalIntegers.unitOfRat` applies this construction both to a
rational unit and to its inverse, when both are integral at \(p\). Their inverse
equations follow by injectivity of the inclusion.
