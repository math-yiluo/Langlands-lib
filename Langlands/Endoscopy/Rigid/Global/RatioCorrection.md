# Comparison cochains over a larger coefficient field

For an inclusion \(i\le j\), let \(Q=Q_j\), \(W=S_{i,E_i}\), and let
\(J,C\) be the idèles and idèle classes of \(E_j\). The action of \(Q\)
on \(W\) factors through \(Q_i\). This is the situation of Tate's
diagram after changing coefficients from \(E_i\) to \(E_j\) in the
comparison of the two third classes in Kaletha, *Global rigid inner forms
and multiplicities of discrete automorphic representations*, §3.1.

`RatioCorrection.Presents f a` relates \(f:W\to J\) to a family \(a\)
of geometric place ratios. For each \(x,y\in W\), the quotient \(f(x)/f(y)\)
must be principal with generator mapping to \(a(x,y)\) in \(\bar F^\times\).
The principal embedding is injective, so the ratios are unique. Multiplying
the generators and applying a Galois automorphism to them prove compatibility
with products and the absolute Galois action. When \(W\) has a reference
point and \(f\) has constant idèle class, taking quotients with the entry at
that point gives such a presentation.

The theorem `comparison` takes two families of idèle entries \(c,d\) on
\(Q^2\times W\) presenting \(a,A\), respectively. Suppose there are two
comparisons, an idèle cochain \(t\) relating these entries and an idèle
class cochain \(b\) relating their images under the class map. Only the
first cochain depends on a place. With the action
\((qf)(w)=q\cdot f(q^{-1}w)\), the entry equation is
\[
 c(q,r)t(qr)=t(q)(q t(r))d(q,r).
\]
The conclusion is the corresponding equation on ratios, with \(q\)
the image of an absolute Galois element acting on the geometric coefficients.

The proof adapts `TateComparison` to the two levels. The discrepancy
\(f(q,w)=[t(q,w)]/b(q)\) is a one-cocycle, by cancellation of the
class equations. On each orbit, fix \(o\) and apply `Index.class_coboundary`
to its stabilizer in \(Q\), obtaining \(z\) with
\(f(d,o)=d z/z\) there. For \(s o=w\), put \(m(w)=s z/f(s,w)\).
The stabilizer identity makes this independent of \(s\), and the
one-cocycle identity gives \(f(q,w)=q m(q^{-1}w)/m(w)\).
The orbits used here are full fibres over base places because the
quotient map \(Q_j\to Q_i\) is surjective.

`correct` chooses idèle representatives \(Z(w)\) of \(m(w)\) and
multiplies \(t(q,w)\) by \(Z(w)/(q Z(q^{-1}w))\). The extra factors
cancel in the entry equation, and the corrected entries have common
class \(b(q)\). Presenting this corrected cochain and using uniqueness
on both sides gives the claimed comparison.
