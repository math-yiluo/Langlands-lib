# Compact differentials from quarter turns

For a compact type $\mu$ and a real compact vector $X$, `compactDifferential`
is the action of $1\otimes X$ on its module. Write $D$ for this action and
$g(t)=\exp(tX)$. The identity `quarter_turn` gives
$$
D=\tfrac12\big(\mu(g(\pi/2))-\mu(g(-\pi/2))\big)
$$
when every eigenvalue of $D$ belongs to $\{0,i,-i\}$. This elementary interpolation
formula is useful for bounding derivatives of matrix coefficients independently
of the compact type. In `generator_quarter_turn` the hypothesis follows from
`generator_spectrum` for a fine compact type and a normalized triple attached
to a reduced restricted root, since the operator tested there is $iD$.

The proof differentiates scalar matrix coefficients using compatibility of the
pair actions at zero and the one-parameter group law. Multiplication by $e^{-ta}$
turns differentiation into application of $D-a$. On an eigenvector this yields
constant rescaled coefficients. A Jordan chain of length two with imaginary
eigenvalue would give a rescaled coefficient with derivative one, by choosing
a functional taking value one on the eigenvector. This contradicts boundedness
on the compact group since the rescaling has modulus one. Induction therefore
reduces every generalized eigenvector to an eigenvector. The generalized
eigenspaces span, and the formula follows by evaluating $e^{ta}$ at the two
specified times for each of the three possible eigenvalues.
