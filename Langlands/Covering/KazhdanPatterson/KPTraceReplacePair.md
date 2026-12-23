# Replacing a pair of roots

`kpTraceReplacePair` replaces the entries at $i<j$ of an ordered list of
complex numbers by real numbers $a,b$, leaving the other entries at their
original indices. `kpTraceNonrealCount` counts indices with nonzero imaginary
part. These operations allow induction at fixed matrix size in the spin
orbital comparison.

For a `RealSpinSpectrum` $z$ suppose $z_j=\overline{z_i}$ with $z_i$ nonreal.
When $a,b>0$ and $w$ denotes the new list, `sign_replace` gives

$$
 \operatorname{kpTraceRealRootSign}(z) =
 \operatorname{kpTraceRealRootSign}(w)\operatorname{kpTraceRealSign}(\Re z_i).
$$

The proof isolates the factor for $\{i,j\}$ in the product over unordered
pairs. A pair with just one altered entry has sign one before and after
replacement. Indeed, the old nonreal entry has a unique conjugate in the
list, and a positive real entry contributes sign one. Symmetry of the pair
factor handles either order. `count_replace` proves strict decrease by
proper containment of the sets of nonreal indices.

`prod_erase_pair` and `prod_replace` split off the two linear factors in the
polynomial product. `exists_exclusions` shows that distinct positive choices
outside a finite set preserve nonvanishing and distinctness of squares. The
excluded set consists of $\sqrt{\Re(z_k^2)}$ for the original indices $k$,
using the real square root with value zero for negative arguments.
