# The product on smooth sections for three specified lifts

Let \(a:S\to P\), \(b:P\to Q\), \(w:S\to Q\) have compact
representatives. `MeromorphicFamily.Composes` asserts
\[
 C(t)F=B(a_*t)\big(A(t)F\big)
\]
as functions on the group for every smooth section \(F\), wherever all
three families are regular at the indicated parameters. The second
operator acts on the representation transported by \(a\). If the three
families are regular on imaginary twists, `Composes.imaginary` specializes
this formula at each imaginary \(t\).

`Normalization.afterCompactLift` realizes the second family using the
ratio from the label of \(a\) to the label of the exact product of the
representatives. `ratio_follow` identifies this ratio with \(b\).
`Smooth.afterCompactLift` gives the smooth integral comparison, with the
root volume determined by the exact endpoint. The first and direct
families are supplied by `atCompactLift`.

The product theorem `Normalization.composes` uses the integral system
laws and `RightDefect` data
\[
 \dot w=\dot b\dot a z,\qquad \sigma(z^{-1})=\delta\,\mathrm{id}.
\]
For entire unit-valued factors \(f,g,k\) on the respective parameter
spaces it assumes \(f(t)g(a_*t)=k(t)\delta\). Apply `product_of_defect`
to the three regular values. Evaluation on a section removes the target
identification by `RightDefect.cast_apply`, and `afterCompactLift_apply`
replaces the second system operator by the operator for \(b\).
This gives `Composes` for the three multiplied families.

`unit_apply` uses the diagonal identity where the extra factor equals
one. For \(Q=S\) and \(w\) the unit lift, `inverse_apply` proves that
the return operator after the first operator is the identity assuming
\(f(t)g(a_*t)=\delta\). It uses `inverse_of_defect`, so only the two
off-diagonal regularity conditions enter.
