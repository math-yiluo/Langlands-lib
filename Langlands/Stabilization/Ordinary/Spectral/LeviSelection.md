# Proper Levi integrals under the selected multipliers

This is the Fourier and limiting argument used in Arthur, *A stable trace
formula III*, §4, Lemma 4.3 and the proof following it, pp. 54–61. The input
is a finite height expansion. The representation-theoretic identification
of this expansion and the estimates on local coefficients are separate.

## Imaginary twists

A `LeviFamily` consists of a parameter $z$ satisfying the real bound of
the strip, an injective linear map $u$ from a real inner product space $Y$
to the real Cartan space, and a Weyl symmetry. The latter witnesses the
Hermitian condition on $z$ and fixes $u(Y)$ pointwise. Orthogonality gives
the same Hermitian condition at every point of the family
$$
 z_y(v)=z(v)+2\pi i\langle v,u(y)\rangle.
$$
Thus `point` lands in the original strip. The family is injective, so the
inverse image of a single finite Weyl orbit is finite. `schwartz` proves
that the transform of a bounded smooth test $a$ restricts to a Schwartz
function $\beta(y)=\widehat a(z_y)$. It uses the lower norm bound for an
injective linear map in finite dimensions.

## Height evaluation and the limit

`atZero` evaluates the finite sum
$$
 \sum_{i\in s} c_i\int_Y F_i(-y)\,\mathcal F\beta(y)\,dy.
$$
The convention is Mathlib's real Fourier transform, with negative sign
and factor $2\pi$ in the forward transform. Given a common Schwartz
density $D$ for this pairing, `atZero_eq` identifies it with
$\int_Y D(y)\beta(y)\,dy$. The density can be obtained from Schwartz
height functions by `exists_heightDensity`. `lattice_limit` uses
`exists_heightDensity_of_lattice` directly for sums of Schwartz translates
weighted by rapidly decreasing lattice coefficients.

For nontrivial $Y$, the exceptional finite set is null. The selected
transform has norm strictly below one elsewhere. `integral_limit` uses
dominated convergence against the absolute value of the density.
`atZero_limit` applies this to the height formula. `Selection.levi_sum`
allows the spaces $Y$ and the indexing sets to vary among finitely many
terms. `Selection.vanish` adds an error satisfying the exponential
multiplier estimate at any fixed cutoff at least as large as the cutoff
of the selection. It yields the vanishing limit used for (4.5) and (4.6)
under these hypotheses.
