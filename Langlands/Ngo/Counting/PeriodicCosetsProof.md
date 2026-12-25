# Finding periodic representatives by an integral Lang correction

`Langlands.Ngo.Counting.periodicCosets` proves `PeriodicCosetsStatement`.
The two assertions on scalars follow by pulling back through $e$, using
`completedFieldAut_integer` for the valuation ring and `completedFixed`
with the lift identified by `completedPoints` for the fixed field.

On the completed field, `IntegralModel.profiniteCosets` applies to the
Galois action because the orbit of each scalar depends continuously on the
Galois element, and the valuation ring is open by `completed_integer_open`.
Write $r$ for the automorphism of $G(L)$ induced by the Frobenius lift
and $V=N(\mathcal O_L)$. Thus for each $g\in G(L)$ some positive $n$
satisfies $k=g^{-1}r^n(g)\in V$. Geometric connectedness gives
connectedness of the special fibre. The integral Lang equation in
`completedLang` for this same $n$ gives $b\in V$ with $k r^n(b)=b$.
Multiplication on the left by $g$ gives $r^n(gb)=gb$, and $gb$ lies in
$gV$ (`periodicRepresentatives_of_lang`).

`transferRepresentatives` carries this result through the change of
coefficients using `rationalTransport_conjugate` and
`rationalTransport_integral`. Finally, choose a periodic representative
of the image coset of a point. By induction the images of all iterates are
represented by the corresponding iterates of that representative.
Injectivity then gives a positive return time for the original point.
