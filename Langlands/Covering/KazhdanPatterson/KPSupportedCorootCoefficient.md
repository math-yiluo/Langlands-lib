# The norm-weighted coroot coefficient on supported power classes

Let \(K\) be a number field containing a primitive \(n\)-th root of unity, with \(n>1\). Use the number-field Kazhdan–Patterson cocycle data and assume that the local Steinberg coroot defects have the prescribed Hilbert-symbol values. Write \(L(a)\) for the canonical adelic lift of the coroot at the idèle \(a\), for a fixed pair of distinct indices. The places in `kpRootLevelPlaces S` are the finite places of \(S\) and all archimedean places.

`KPSupportedCorootCoefficientStatement` and `kpSupportedCorootCoefficient` give a finite sum formula for
\[
W(a)=|a|_{\mathbb A}^{-1}f(L(a)).
\]
The function \(f\) is genuine for a faithful complex coefficient character, is left invariant under the rational diagonal matrices lifted through a splitting, and satisfies
\[
f(L(a^n)x)=|a^n|_{\mathbb A}f(x).
\]
It is right invariant under the group of lifted level elements that are trivial at a prescribed set of places of the form `kpRootLevelPlaces seed`. There is a finite enlargement \(S\) of `seed` containing the finite places where the degree has absolute value different from one. The restriction of \(W\) to idèles supported at \(S\) descends to `SupportedRootClasses K d S`, with \(d\) the positive natural number of value \(n\). The sum of the descended function is \(n^{|S|+r_1+r_2} f(1)\), where \(r_1+r_2\) is the number of archimedean places.

The proof uses `kpSupportedRootAverage` to choose \(S\) so that the Hilbert pairing descends to supported power classes. An idèle \(b\) in the denominator of the quotient has the form \(q^n u\). To construct \(q\), choose local \(n\)-th roots of \(b\) at the places of `kpRootLevelPlaces S` and put one at the other places. Then \(u\) is one on those specified places and is an integral unit at each finite place, so \(|u|_{\mathbb A}=1\).

At a finite place outside \(S\), each transvection in the coroot word for \(u\) has an integral parameter even after rescaling by \(n^{-1}\). Its section lies in the lifted level, so the powers and products forming the coroot lift lie there as well. At a place in `kpRootLevelPlaces S` the local coroot lift is the identity by the coroot defect formula at \((1,1)\). These local lifts exhibit \(L(u)\) in the right stabilizer of \(f\).

The Hilbert pairing is trivial on a power \(q^n\) and on the denominator of the supported quotient when paired with a supported idèle. Consequently the coroot multiplication law gives \(L(ab)=L(q^n)L(a)L(u)\) for supported \(a\). Right invariance absorbs \(L(u)\), while the factor \(|q^n|_{\mathbb A}\) from left translation cancels the corresponding norm weight. This gives the equality on representatives used by `Quotient.lift`.

For principal translation, the idelic product formula gives norm one and `kpCorootPrincipalTranslation` gives the scalar from the Hilbert pairing. The resulting covariance is the hypothesis of `kpSupportedRootAverage`. Its sum has the asserted value because the identity class has coefficient \(f(1)\). This argument derives the global class average from the coroot lift laws and Hilbert orthogonality. It is the arithmetic step in the root-divisor comparison of Kazhdan and Patterson, *Metaplectic Forms*, pp. 107–113.
