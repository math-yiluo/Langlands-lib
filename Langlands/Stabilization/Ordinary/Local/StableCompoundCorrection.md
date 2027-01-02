# Simultaneous correction at finite places

`StableCompoundCorrectionStatement` gives a criterion for passing from
regular stable rows to singular fibres in finite sums of products. It is
a consequence of the local expansion method of Arthur, *A stable trace
formula III*, §3, pp. 34–38, (3.5)–(3.7), and the ordinary germ method
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4, pp. 401–405. The application in view is the stable
comparison for compound forms in Arthur, *A stable trace formula I*,
§6, pp. 86–87, Local Theorem 1′ and Propositions 6.1–6.2. The product
criterion is derived here.

## Data

Take a finite set of places \(W\). At each \(w\) fix a nonarchimedean local
field of characteristic zero, source Levi inclusion \(L_w:M_w\to X_w\),
germ centre \(D_w\) on \(M_w\), and stable source \(S_w\). Specialize to
the identity twist in the ordinary case. Use the normalizations in
`StableGermCorrection`, including the fixed Haar coordinates, quotient
measures and normalized orbital evaluations in each stable row. Write
\(r(i)_w\) for that row at \(i_w\), and \(u(i)_w\) for its ordinary
Shalika projection at \(D_w\). Use the product of the parameter filters
at the centres restricted in each variable to ambient regular indices.
Write \(B_w\) for `stableSourceOver` on the semisimple fibre at the centre.

`stableCompoundCorrections` is the complex span of pairs \((H,h)\) with
one pair \((b_w,h_w)\) in `stableGermCorrections` per place and
\[
 H(\delta)=\prod_w b_w(\delta_w),\qquad
 h(i)=H(r(i))-\prod_w\bigl(b_w(r(i)_w)-h_w(i_w)\bigr).
\]
Here \(H\) is multilinear on the full distribution spaces. The local pairs
allow quotient tests with zero correction and stable weighted evaluations
with their expansion terms. Using just the top correction in the latter
case requires the stable kernel and local induction conditions of
`StableGermCorrectionTerm`. The product formula retains all cross terms.

## Conclusions

For any multilinear \(H\), eventual vanishing on \(u(i)\) is equivalent
to vanishing on \(\prod_w B_w\). For every pair in the span,
\[
 H(r(i))-h(i)=H(u(i))
\]
eventually. Thus \(H\) vanishes on the product of the fibres exactly when
\(H(r(i))=h(i)\) eventually. If the raw values \(H(r(i))\) already vanish
eventually, this amounts to eventual vanishing of the **total** correction.
One can apply this to the difference of two sums of products without
assuming cancellation in separate factors. Moreover, if two first
components agree on every tuple of stable geometric distributions, the
second components agree as germs. The criterion supplies neither a
splitting formula for a particular compound form nor the regular
comparison or the vanishing of its correction.
