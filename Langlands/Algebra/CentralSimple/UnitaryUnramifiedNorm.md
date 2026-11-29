# Valuations and norms at nonsplit unramified places

Use the nonsplit completion \(L=E_q\) over \(K=F_w\) and let \(c\) be
its conjugation from `UnitaryNonsplitPlace`. `valuation_completedConj`
shows that \(c\) preserves the normalized multiplicative valuation.
As a linear automorphism of a finite-dimensional space over \(K\), it
is continuous. The criterion \(v(x)<1\) is equivalent to \(x^n\to 0\).
Conjugation and its inverse preserve this criterion, so the two
valuations are equivalent. Surjectivity onto the normalized value group
then gives equality.

Assume \(q\) has ramification index one over \(w\).
`exists_conj_mul_eq_of_valuation_pow` takes a fixed element \(z\in L\)
with \(v(z)=v(a)^d\), where \(a\ne 0\) and \(d\) is even. It produces
\(b\) with \(c(b)b=z\). The element \(x=\operatorname{Tr}_{L/K}(z)/2\)
maps to \(z\). The ramification index identifies the restriction of
the normalized valuation on \(L\) with the normalized valuation on \(K\).
Choose \(t\in K^\times\) of value \(v(a)\) by surjectivity. Then
\(x/t^d\) is a unit. The unramified unit norm theorem
`exists_localNorm_eq_of_ramificationIdx_eq_one` provides a unit norm
preimage. Multiplying it by the image of \(t^{d/2}\) gives the desired
preimage, since the norm on the ground field is the square.

This is the unramified quadratic norm step in the determinant argument
of Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969),
§5.7, printed pp. 86–87 (PDF pp. 92–93).
