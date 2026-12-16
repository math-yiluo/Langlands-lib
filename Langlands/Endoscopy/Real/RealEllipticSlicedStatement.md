# Comparing the elliptic sums in signed coordinates

This module models the two slices of [Kaletha–Mezo, §§6.9–6.10, (6.9.5),
Lemma 6.10.1 and (6.10.1)–(6.10.3)](https://arxiv.org/abs/2605.06922v1)
for the real even orthogonal calculation of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
It treats the finite elliptic sums on the torus charts. The identification
with representations and with matching elements of a given endoscopic datum
requires additional results.

## Symplectic classes

Write \(W\) for the signed permutations of the \(m\) ordinary planes. For a
sign tuple \(r\), let \(W_r\) preserve its two sign blocks. `Conjugate r a b`
requires a complex linear isomorphism preserving the standard alternating
form and the two sign blocks, intertwining the diagonal actions with weights
\((a_i,a_i^{-1})\) and \((b_i,b_i^{-1})\) on ordinary planes. This is
conjugacy in the product of two symplectic groups over the complex numbers.

`RealEllipticSlicedStatement` asks that, if the twisted spectrum of \(a\)
is simple, this conjugacy be equivalent to matching the ordinary multipliers
of \(a\) with those of \(b\) by an element of \(W_r\). The simplicity condition
includes separation from the two distinguished eigenvalues \(1,-1\). The
criterion is suggested by following the distinct eigenlines and pairing
each line with its reciprocal. A signed permutation can be made symplectic
by inserting a minus sign on one axis of every exchanged pair.

In the rest of the module let \(u\) be a compact tuple of simple twisted
spectrum. In pullback notation \((wv)^*u=v^*(w^*u)\) on ordinary planes.
Under the conjugacy criterion, `orbit` proves that the tuples for \(w'\) and
\(w\) are conjugate exactly when \(w'=wv\) for some \(v\in W_r\). The key
point is uniqueness of signed matching against a simple spectrum.

Given the sign orbit statement and a section \(c_r\) of that orbit,
`decomposition` gives a bijection
\[
 (z,v)\longmapsto c_r(z)^{-1} v,\qquad z\in\mathrm{Assignments}(r),\quad v\in W_r.
\]
The proof inverts the bijection of `EllipticSum.Section.bijective`, including
inversion within the stabilizer. Consequently `classes` gives exactly one
representative \(d_z=c_r(z)^{-1}\) per complex conjugacy class in the
family of tuples \(w^*u\). Here \(z\) ranges over assignments fixing the last
sign and the number of positive signs.

## Two expansions

Write \(s,t\) for the source and target chart signs and \(b\) for the
character weight, zero on the last plane. Put \(Q(n)=n(n+1)/2\) and
\(Q_H=Q(p)+Q(q)\) for the two sizes \(p,q\) of the ordinary blocks of \(r\).
For a section \(c_t\) and real conjugate coordinates \(x_v\) agreeing with
\(v^*u\) on ordinary planes, `realSum` is
\[
 (-1)^{Q(m)}\sum_{z\in\mathrm{Assignments}(t)} L(z/s,r)
   \sum_{v\in W_t}\frac{\chi_b(c_t(z)^* x_v)}{D_G(c_t(z)^* x_v)} .
\]
Here \(D_G\) is the twisted chamber product. In (6.9.5) and (6.10.3) the
pairing at the inverse parameter is itself inverted. `characterTerm`
therefore uses \(\chi_b\), whereas `EllipticSum.quotient` uses its inverse.

For a factor \(D\) on signed orders, `relatedSum` is
\[
 (-1)^{Q_H}\sum_{z\in\mathrm{Assignments}(r)} D(d_z)
   \sum_{v\in W_r}\frac{\chi_{b+\mathrm{shift}(r)}((d_z v)^* u)}
   {\det(1-\mathrm{Ad}((d_z v)^*u)\mid\mathfrak u_H)} .
\]
`expand_real` uses the real sign orbit with left multiplication by \(W_t\).
`expand_related` uses the inverse section and right multiplication by
\(W_r\), taking \(D\) to be `EllipticCross.blockFactor`. Its invariance lets
it enter the inner sum. `compare_term` cancels the resultant and weight shift
in these expansions using `RealEllipticCrossStatement` and the connected
chamber determinant formula. Simple spectrum justifies the divisions.
Since \(Q(m)=pq+Q_H\), `compare_sums` proves equality assuming the sign
orbit, connected determinant and cross product statements.

## Lifted factors

`comparison` also assumes the symplectic conjugacy criterion and the twisted
discriminant and chamber determinant statements. It uses a normalized
pairing and a duality isomorphism with the restriction property of
`RealEllipticCompoundStatement`. It takes real representatives, complex
Weyl lifts and compatible cycles representing them. The connected character
on each lift must equal the shifted character on the corresponding tuple.
The proof applies `EllipticCross.factor_eq` and `conjugate_coordinates`.
The factor built from II, reciprocal III and reciprocal IV, with epsilon
and I set to one, is constant on the above conjugacy classes and gives
the same equality of the two sums.

`identity_comparison` specializes to the identity projection on the ordinary
circles. It assumes in addition the pairing, compound duality and complex
Weyl statements, obtains the real representatives and duality, and uses
canonical cycles and a connected character defined by the shifted weight.
This specialization concerns the identity lift only. Neither comparison
establishes the Harish-Chandra character formulas, the endoscopic root datum,
the splitting invariant, or the passage from the elliptic slice to all
strongly regular elements.
