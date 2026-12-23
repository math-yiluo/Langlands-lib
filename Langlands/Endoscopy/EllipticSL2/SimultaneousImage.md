# Simultaneous elliptic transfer for distinct quadratic extensions

Fix a finite family of nonsquares $d_i$ over a characteristic-zero nonarchimedean local field $F$, with $d_i d_j$ nonsquare for $i\ne j$. Choose one Haar measure on $\mathrm{SL}_2(F)$, Haar measures on the norm-one tori $T_i$, nonzero normalization scalars $L_i$, and nonzero pinning parameters $t_i$. Then `range_simultaneousTransfer` gives
$$\operatorname{im}\left(f\longmapsto (T_i(f))_i\right)
=\prod_i \mathcal S(T_i)^{z\mapsto z^{-1}},$$
where $T_i(f)$ denotes the corresponding nonarchimedean transfer. The result is for this family of distinct elliptic data. It uses the elliptic orbital differences from Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1), through `DilationTransfer` and `NonarchimedeanImage`.

Write $D_a$ for pullback by conjugation by $\mathrm{diag}(a,1)$ and $\chi_i(a)$ for the quadratic norm character. A transfer $T_i$ has $T_i(D_a f)=\chi_i(a)T_i(f)$. Each character is nontrivial by the norm index, and the Hilbert symbol separates any two by the square-class hypothesis. Every inversion-invariant test occurs individually by `range_nonarchimedeanTransfer`.

For a prescribed value at $i$, first take any individual preimage. Apply $(D_a-1)/(\chi_i(a)-1)$ with $\chi_i(a)\ne 1$. This preserves that value and places the result in `differences dilateTest`, the span of $D_a f-f$. For each $j\ne i$, choose $b$ separating the two characters and apply
$$\frac{D_b-\chi_j(b)}{\chi_i(b)-\chi_j(b)}.$$
This kills the $j$ coordinate, preserves the $i$ coordinate and all previously obtained zero coordinates, and preserves the span of differences. `isolate_target` implements this induction, and `realize_family` adds the isolated tests. The reverse inclusion is individual inversion invariance.

In `simultaneousTransfer_prescribe` one can also keep the class of any given initial group test modulo the span of differences, by realizing just the change in its target family. Consequently every linear map invariant under all $D_a$ retains its value by `differences_le_ker`.
