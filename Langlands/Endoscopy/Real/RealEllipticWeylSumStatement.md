# Combining the real elliptic Weyl sums

Fix a sign tuple \(t\) on the \(m+1\) planes and write \(W\) for the signed
orders of the ordinary planes. Let \(W_t\) be the stabilizer of \(t\) for
pullback. The type `Assignments t` consists of sign tuples \(z\) with
\(z_{\rm last}=t_{\rm last}\) and the same number of positive planes as \(t\).
`RealEllipticWeylSumStatement` asks that these be exactly the \(w^*t\) for
\(w\in W\), and that they number \(\binom{m}{p}\), where \(p\) counts the
positive **ordinary** planes of \(t\). The count reflects the choice of
which ordinary indices carry the positive signs. Swapping the axes in a
plane has no effect on its sign.

Assuming this statement, the module obtains a section \(z\mapsto w_z\)
with \(w_z^*t=z\). For every such section, `Section.bijective` identifies
\((z,v)\mapsto v w_z\) with a bijection from `Assignments t` times \(W_t\)
to \(W\). The proof recovers \(z\) by pulling back \(t\), then recovers \(v\)
by division on the right. In `compose` the permutation is composed in that
order and the inversion bits are added modulo two after reindexing.

Let \(u\) be a compact point in a chart \(F\) of signs \(t\), let \(s\) be the
source signs and \(r\) the sign part of a frequency. Write \(D\) for the
product in `EllipticDenominator`, \(\chi_b\) for `ellipticCharacter` and
\(L\) for `signLabel`. With \(b_{\rm last}=0\), `Section.combine` proves
\[
 \sum_z L(z/s,r)^{-1}\sum_{v\in W_t}
       \frac{\chi_b(w_z^*x_v)^{-1}}{D(w_z^*x_v)}
 =\sum_{q\in W}\frac{(L(q^*t/s,r)\chi_b(q^*u))^{-1}}{D(q^*u)}
\]
whenever \(x_v\) agrees with \(v^*u\) on ordinary planes. Indeed the pullback
under \(v w_z\) agrees there with the iterated pullback, and both the
character and the product ignore the last coordinate. This finite identity
uses field division in Lean. The nonvanishing needed for geometric
application comes from regularity.

If a real twisted element \(\delta\) realizes \(u\), `conjugate_coordinates`
proves this agreement for coordinates \(x_v\) of \(n_v^{-1}\delta n_v\),
where \(n_v\) has signed order \(v\). Extending the conjugation identity to
complex points gives the pullback corrected by a torus coboundary, trivial
on the ordinary planes. `representatives` provides such choices assuming
`RealEllipticWeylStatement`. The separate result `fixed_signs` also uses
`RealEllipticRationalWeylStatement` to exhaust the fixed real classes.

For simple spectrum, `Section.comparison` further assumes the twisted
determinant formula and a normalized pairing. It replaces the right side
by the sum of the pairing at the inverse dual class divided by the determinant
of one minus the twisted adjoint action on `lower`. Each determinant is
nonzero by `term_eq`. This holds for arbitrary rotational corrections of
the complex lifts and any cycle representatives satisfying `Represents`.

This calculation models the passage from (6.9.2) to (6.9.5) in Kaletha–Mezo,
[§6.9, pp. 70–72](https://arxiv.org/abs/2605.06922v1), for the even
orthogonal setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1](https://arxiv.org/abs/2410.13504v3). The common sign is
omitted from both sides. Identifying the summands with representation
characters and identifying the contributing packet members are further
requirements for the character relation.
