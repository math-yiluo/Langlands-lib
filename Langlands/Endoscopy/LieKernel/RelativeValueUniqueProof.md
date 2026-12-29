# Independence of the relative Lie factor

`relativeValueUnique` proves [the uniqueness statement](RelativeValueUnique.md)
in a fixed ordinary context \(C\) satisfying `C.CarriesRoots`. Suppose \(v\)
is a relative value for diagrams \(d,d'\) and \(w\) is a relative value for
diagrams \(e,e'\) of the same two pairs in the same order. We compare the
values in two steps so that the auxiliary data for \(w\) can be arbitrary.

First, apply [`RelativeValue.transport`](RelativeValueTransport.md)
with the connected reductivity of \(S\) and the root compatibility of \(C\)
to obtain a witness for \(v\) on \(e,e'\). In this transport the two splitting
terms acquire multipliers \(\delta,\delta'\) from the changes of lifts.
The pairing on the invariant quotient acquires the inverse of their ratio,
so the new witness has value
\[
  \frac{I\delta}{I'\delta'}\,\mathrm{III}\,\delta^{-1}\delta'
  = \frac{I}{I'}\,\mathrm{III} = v.
\]

Now both witnesses use \(e,e'\).
[`RelativeValue.eq_of_same_diagrams`](RelativeFixedDiagram.md) compares
their quotient tori, cocycle classes and dual characters and identifies
the splitting terms for each fixed diagram. Applying it with `C.CarriesRoots`
to the transported witness and the given witness for \(w\) yields \(v=w\).
This proves uniqueness whenever the two values are given.
