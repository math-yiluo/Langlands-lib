# Height periods of a same-Levi entry

This is an internal reduction for the dependence on parameters of the
unnormalized operator in Arthur, *The Endoscopic Classification of
Representations*, §2.3, (2.3.8). It follows from the integral formula
`LeviParabolic.Realizes` and the finite expansions in
`SameLeviFamily.MeromorphicOn`.

Fix a Levi subgroup \(M\), two decompositions \(P,Q\) with Levi \(M\), a
subgroup \(K\), and a homomorphism \(H:M\to\mathbb Z^\iota\) with finite
index set \(\iota\). `P.AnnihilatesHeights Q K H δ` means that for each
\(n\in N_Q\) one can write \(n=pk\) with \(p\in P,\ k\in K\) such that
\[
  \sum_i \delta_i H_i(\operatorname{pr}_M p)=0.
\]
The projection uses the splitting of \(P\). The condition is stable under
complex scalar multiplication. If these heights are all proportional to
one vector, the condition holds for differences of parameters with equal
pairings against that vector.

## Comparison of the integrals

For the unramified twists of a representation \(\rho\) of \(M\), let
\(f\) be a flat family of sections for \(P\). If \(s-t\) annihilates
the heights, the two values \(f_s(nk)\) and \(f_t(nk)\) coincide for
every \(k\in K\). Indeed the transformation formula for flat sections
compares them by the exponential of the height pairing times \(-\log q\).

Suppose \(M\) is closed, \(\ker H\) is open, and \(\rho\) is smooth.
Where both operators realize the integral with the same measure, the
integrands agree by the preceding comparison on representatives of
\((N_P\cap N_Q)\backslash N_Q\). Each smooth functional for \(\rho\)
is smooth for each twist, as one sees by intersecting its open stabilizing
subgroup with \(\ker H\). Thus both weak integrals are weak integrals
for \(\rho\). Uniqueness for this representation gives the equality of
the outputs on \(K\).

## Continuation

`SameLeviFamily.MeromorphicOn.height_periods` assumes that the family
realizes the integrals on nonempty open sets, which may vary with the
ordered pair. For a fixed pair it gives a nontrivial entire denominator
\(D\), common to all flat inputs. The same expansion gives `AlongCurve`
for any curve along which \(D\) is eventually nonzero near zero on the
punctured domain.

Choose \(a\) in the open set of realization with \(D(a)\ne0\). For a
flat input, evaluate the output at a point of \(K\) and apply an algebraic
linear functional. The resulting scalar \(F\) has an entire numerator
\(A=DF\) wherever \(D\ne0\), since the flat outputs in the expansion
are constant on \(K\). Put \(X(z)=a+z(s-a)\) and \(Y(z)=a+z(t-a)\).
Their difference \(z(s-t)\) still annihilates the heights. Near zero the
integral comparison gives
\[
   D(Y(z))A(X(z))=D(X(z))A(Y(z)).
\]
Both sides are entire in \(z\), so the equality holds at \(1\). Cancelling
the denominators when \(D(s)D(t)\ne0\) proves the scalar equality.
Algebraic linear functionals separate vectors, giving the asserted
equality on \(K\). No assertion is made about the assigned values of
the family at zeros of \(D\).
