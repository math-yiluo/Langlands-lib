# Transfer on an omitted elliptic square class

Let $d_i$ be a family of nonsquares in $F$, with no finiteness or distinctness
assumption. `OmitsSquareClass d e` means that $e d_i$ is a nonsquare for every
$i$. For nonzero parameters this says that no $d_i$ represents the square class
of $e$, since $e d_i=(e/d_i)d_i^2$. The transfer results take $e$ nonsquare.
Write $T_c$ for the norm-one torus of $F(\sqrt c)$ and $\mathcal T_c$ for
transfer to $T_c$. Use a single Haar measure on $\mathrm{SL}_2(F)$ and choose
the torus Haar measures, additive characters and pinning parameters independently.

For a group test $f_0$ and any inversion-invariant test $g$ on $T_e$, there is a
group test $f$ with the same regular stable integrals as $f_0$, including the
split integrals, such that

$$
 \mathcal T_e f = g, \qquad
 \mathcal T_{d_i} f = \mathcal T_{d_i} f_0 \quad\text{for every }i.
$$

* `exists_realTransfer_omitted` treats smooth compactly supported tests over
  the reals. All negative real numbers represent one square class, so the
  omitted-class hypothesis here forces the original family to be empty.
* `exists_padicTransfer_omitted` treats Schwartz–Bruhat tests over a p-adic field.

## Argument

The single-torus range theorem gives a test $f_1$ with transfer $g$. Adjoin the
new parameter at `none` in `Option ι`. Use $f_1$ there and $f_0$ at each `some i`.
The trace compatibility equations within each part follow from the respective
single group test. A mixed equation would require a common regular trace. For a
torus point $x+y\sqrt c$ of norm one, this trace is $2x$ and its discriminant is
$4cy^2$ with $y\ne 0$. Thus `isSquare_of_regular_sameTrace` contradicts the
omission hypothesis. The simultaneous image theorems of `TraceImage` now give
one group test with all these targets in the prescribed stable class.

This is a consequence of the elliptic transfer calculation in the normalization
of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example
3.37, pp. 74–75, combined with the image and trace results in this Library.
