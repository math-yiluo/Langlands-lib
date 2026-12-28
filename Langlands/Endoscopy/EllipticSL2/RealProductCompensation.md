# Compensation on principal lifts

For elliptic SL₂ the full finite norm product gives a particular
compensation for the real comparison. This module determines the freedom
in this choice for prescribed orbital coefficients, and tests whether
the auxiliary coefficients can be kept fixed when the lifts change.

## Interpolation for fixed lifts

Let the finite nonempty family of real places enumerate all infinite
places of a number field \(K\), without repetitions. Take \(d\) nonsquare
over \(K\) and at each real place. Use a finite set \(S\) of finite
places and an open coordinate window \(W\) for sampling. Let \(z_j\)
be a finite injective family of real tuples with zero imaginary parts,
with singular measures \(A\). A finite family of quadratic units \(x_k\)
has real Hilbert images \(z_{\pi(k)}\). The regular rows use principal
pairs from `sampleUnit`, non-norm representatives \(u_i\), and quotient
measures compatible with group Haar measures \(\mu_i\) and torus measures
\(dt_i\). Use \(\chi_i\) satisfying `IsChi` and \(\theta_i\) whose pullback
along the Hilbert map cancels the root parameter of \(\chi_i\). The
smooth auxiliary character at each real place is the relative norm
modulus. The auxiliary rows may have any common unit rescaling at each
sample.

Write \(B(x)\) for `finiteProduct x`. The group coefficients \(p_{j,e}\)
and lift coefficients \(b_k\) are finitely supported functions of the
finite tuple \(w\). `principal_auxiliary_iff` says that auxiliary
interpolation holds precisely when, at each \(w\), the array
\((p_{j,e}(w))_{j,e}\) equals `weights` for the vector
\[
 j\longmapsto\sum_{\pi(k)=j} b_k(w)/B(x_k)
\]
with measures \(A\) and factors `factors μ dt (realLambda ∘ a) t`.
Indeed `principal_character` rewrites the comparison character as
\(B(x_k)^{-1}\) by `principal_product`. The genuine weight of a
principal pair is one, so `finite_auxiliary_iff` gives the formula.

For the remaining interpolation results take \(dt_i\) Haar as well.
Given genuine interpolation with the same \(p\) and lift coefficients
\(c_k\), `principal_compensation_iff` equates the displayed sums with
\(\sum_{\pi(k)=j} c_k(w)\). The proof uses `finite_genuine_iff` and
injectivity of `weights` for the nonzero real factors. If \(\pi\) is
injective, each occupied fibre is a singleton. Thus `principal_unique_iff`
forces exactly \(b_k=B(x_k)c_k\), the family `principalMass c x`.

## Independent variation

For any finite set \(T\) of finite places, `principalFibre T x` lets
each lift vary independently, keeping its global Hilbert image and every
individual norm modulus on \(T\) fixed. `fixed_principal_iff` shows that
auxiliary interpolation holds for every such choice with fixed group and
auxiliary coefficients, allowing a fresh unit rescaling of the regular
rows for each choice, exactly when both coefficient families vanish.
This result requires neither a genuine interpolation hypothesis nor
injectivity of \(\pi\).

The proof compares two choices differing at one index. The scalar
change in `RealProductScalar` preserves the required data and changes
the full finite product. Injectivity of `weights` equates the two
normalized sums. Subtraction leaves a single term, forcing that
coefficient to be zero (`collect_constant_zero`). Doing this at every
index and tuple forces the group coefficients to vanish by the same
interpolation formula. Conversely the zero families work with rescaling
one. The independent changes are essential to the argument when several
lifts project to one point.
