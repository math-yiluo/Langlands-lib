# Separation of fine compact labels by the bottom spectrum

`equivalent_of_compactBottom` proves that two fine compact labels admitting the same compact bottom are equivalent. The proof establishes `BottomSpectrum` at the common value `bottomValue` and applies `BottomSpectrum.separation`. No occurrence in an induced module is needed for this conclusion.

Let $Z$ be the compact grading point. For a compact Levi element $Y$ with image $X$, `twistedScalar` adds the transfer trace to `leviScalar`. Write $B$ for the complex trace form. In simultaneous real adjoint eigenbases write $d,f$ for the compact degrees of $Z,X$ and $e,g$ for the full degrees. Put $T(d,f)=\sum_{d_i>0} f_i$ and $H(f)=\tfrac12\sum_i\max(f_i,0)$. By `nilradical_trace_split` and the trace on positive grading spaces, `twistedScalar_re` gives
$$
\operatorname{Re}\mathrm{twistedScalar}(Y)=\operatorname{Re} B(Z,X)+\tfrac12 T(e,g)-T(d,f).
$$
At $X=Z$ this becomes $\operatorname{Re} B(Z,Z)+H(e)-2H(d)$, the real part of `bottomValue`. The scalar assertion for this direction is `bottom_scalar`.

For an aligned conjugate $X=\operatorname{Ad}(k)Z$, `joint_compact_bases` gives the bases above. The zero degrees of $Z$ give the Levi bases by `zero_basis`. For an eigenvalue $a$ of $Y$ on the fine label, `bottom_bound` bounds the real part of $a-\mathrm{leviScalar}(Y)$ by $H(g|_{e=0})-2H(f|_{d=0})$. Adding the twisted scalar and using `zero_positive_le` for the full degrees and `zero_positive_eq` for the aligned compact degrees bounds $\operatorname{Re}(a+\mathrm{transferTrace}(Y))$ by
$$
\operatorname{Re} B(Z,X)+H(g)-2H(f).
$$
Conjugation preserves the two half sums, so $H(g)=H(e)$ and $H(f)=H(d)$. If $X\ne Z$, positivity of the trace form on the nonzero self-adjoint difference $X-Z$, symmetry and conjugation invariance give $\operatorname{Re} B(Z,X)<\operatorname{Re} B(Z,Z)$. This proves `bottom_strict` and completes the spectrum criterion.
