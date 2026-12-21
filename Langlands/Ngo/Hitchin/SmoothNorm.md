# Smoothness of the norm presentation

The norm presentation in the proof of Ngô, *Fibration de Hitchin et
endoscopie*, Lemma 6.6 (pp. 30–32), motivates this smoothness calculation
for the Picard components in *Le lemme fondamental pour les algèbres de
Lie*, Proposition 4.10.3 (pp. 72–73). The argument works for the algebraic
maps of `FixedNorm` over an arbitrary base $S$.

Let a finite group $G$ act on a smooth affine commutative group scheme
$K$. Write $W$ for the group scheme with power coordinates indexed by $G$.
Suppose $W$ is locally of finite type over $S$ and $n=|G|$ is invertible
on $S$. Then `fixedGroup_smooth` proves smoothness of the fixed group.
The kernel presentation gives local finite presentation. For a square-zero
thickening over an affine base open, lift a fixed point $x$ arbitrarily to
$K$. Its norm in $K$ is fixed and reduces to $x^n$. By `NormLifting.lift_root`
there is a unique root reducing to $x$. Translating the root by any element
of $G$ preserves both conditions. The root is therefore fixed and lifts the
original point in the fixed group. This gives the test criterion for smoothness.

Suppose in addition that $W$ is separated over the base. The fixed group
is affine. Multiplication by $n$ on it factors through the norm via the
inclusion, so `NormLifting.smooth_of_nsmul` gives `fixedNorm_smooth`.
The full scheme kernel `normKernel` is affine and smooth, by closedness
of the kernel and base change of the norm along the identity section.
When $W$ is smooth, `toNormKernel_smooth` gives smoothness of the map of
differences into that kernel. It uses the same criterion with the
factorization through `negativeDiagonal` from `kernel_diagonal`.
Smoothness here does not include surjectivity onto all components.
