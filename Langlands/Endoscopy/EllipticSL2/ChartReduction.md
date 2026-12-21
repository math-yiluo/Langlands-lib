# Reduction to the upper-right coordinate chart

Consider the elliptic orbital difference in Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1). Use the setting of
[Schwartz–Bruhat transfer](SchwartzTransfer.md) with a Haar measure on the
group, a continuous nonarchimedean absolute value $v$, two norm classes
and a nonnorm $u$. The theorem `exists_upper_test` replaces **any**
Schwartz–Bruhat input by a Schwartz–Bruhat function vanishing whenever
the upper-right matrix entry is zero. Their images under
`regularTransferLinear` are identical, including the common convention
of zero at singular points.

The reduction uses two changes of variables. First, [diagonal conjugation](Dilation.md)
$D_u$ exchanges the two orbital integrals. Hence `regularTransfer_alternatingTest`
allows us to replace $f$ by
$$
 h=\tfrac12(f-f\circ D_u).
$$
This function vanishes on the diagonal matrices. Let $g$ agree with $h$
where $v(\delta_{10})<v(\delta_{01})$ and be zero elsewhere. At equality
with both entries nonzero, local constancy of $v$ on units applies.
Where both entries vanish, $h$ vanishes on a neighborhood. Together with
openness of the strict inequalities, this gives local constancy of $g$.
Its support is contained in that of $h$.

Now $g$ vanishes for $\delta_{01}=0$, while $h-g$ vanishes for
$\delta_{10}=0$. Conjugate the argument of $h-g$ by a Weyl representative
interchanging these entries up to sign. This leaves both orbital integrals
unchanged by right invariance of Haar measure. Adding $g$ gives the
claimed test. This argument still permits noncentral matrices of trace
$\pm2$ in its support.
