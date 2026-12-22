# Positive systems for the two orders of induction

For a Vogan character datum and a real parabolic pair whose split component is that of the Cartan, `rootArrangement` uses the underlying real space of the complex Cartan dual. Restriction to the real Cartan is injective. The reducedness theorem for real Cartan roots therefore applies to this arrangement.

Write $p$ for `splitDegree`, the real part of evaluation on the regular split element, and $q$ for `compactDegree`, the real linear form given by `rootDegree`. A nonzero restriction of a root to the split part is a restricted root, as seen from the real and imaginary parts of a root vector. Consequently $p$ vanishes on a root precisely when the root is imaginary. Regularity of the character then makes $q$ nonzero there. The lexicographic orderings $(p,q)$ and $(q,p)$ define the chambers `splitFirst` and `compactFirst`. Thus `RootArrangement.Chamber.gallery` applies.

Every root $\alpha$ positive in the first and absent in the second satisfies $p(\alpha)>0>q(\alpha)$. Pullback by the Cartan involution negates the split evaluation and preserves the compact one. Hence $-\theta\alpha$ belongs to both chambers and persists along the gallery.

`disputed_coroot_negative` assumes that the split exponent agrees with the datum and has nonpositive real part on the trace duals of positive restricted roots. The trace representative of $\alpha$ has split component equal to the trace dual of its positive restriction. Its compact contribution to the weight is $q(\alpha)$ by `compactWeight_rootDual`. Multiplying the sum by the positive normalization of the coroot gives a strictly negative real part.

These are internal consequences of the Cartan decomposition, the trace pairing and the Vogan character hypotheses. They supply the root and weight signs in a comparison by changes of polarization.
