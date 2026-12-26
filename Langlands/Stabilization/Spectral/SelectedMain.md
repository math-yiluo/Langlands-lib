# Rapid trace norm decay at fixed spectral data

`SelectedMainStatement` concerns the main term ($M=G$) in the discrete part
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. This is a derived analytic estimate for the normalized
realization. Its ingredients are polynomial bounds for compact profiles on a
selected subspace, rapid approximation of the infinite factor and Fourier decay
along the split centre.

Fix a height datum `B`, a slice, and assume the twisting automorphism preserves
the canonical split centre. Take a restricted level `L`, a finite set `V` of
finite places, and an integrable restricted tensor at `L,V` with smooth,
compactly supported infinite factor.

For each label $s$ (infinitesimal character and away data), the compression
`mainOp` to the corresponding selected span for the normalized action is trace
class at every frequency $p$. For every natural number $r$ there is a
nonnegative constant $C$ such that in every Hilbert basis indexed by a subset
of the selected space its trace norm is bounded by
$$ C(1+\|p\|)^{-r}. $$
The constant may depend on the label, test and order. On each finite set of
labels `TraceNormEstimate` holds, including measurability of the traces and
integrable majorants of the trace norms. No summability over an infinite
family of labels is asserted here.
