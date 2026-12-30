# First-order evaluation on the generic fibre

`HasJet M s W f v` records a regular function on the generic fibre of a
model $M$ over $R$ with fraction field $K$. Its values at integral
sections agree with the given function $f$ on their generic points, and
its derivative at $s$ along the right translate of $W$ is $v$. The
witness lies in $K\otimes_R D$, for $D$ the coordinate algebra of the
model. This internal predicate keeps both evaluations tied to one
witness when scalar denominators are cleared later.

`jet_linear` combines witnesses for the entries of a vector by expanding
a linear form against the standard basis. For a matrix representation
and a vector, `jet_matrix` uses the entries of the action on this vector
at `universalPoint`. Naturality gives both evaluations. At the translated
tangent, the constant factor first acts by the generic point of $s$.
Taking the second coefficient in the ensuing matrix product gives the
tangent matrix applied to the resulting vector. Applying this to the
adjoint representation in finite Lie coordinates and using the bracket
formula for its differential proves `jet_adjoint`. For any linear form
$\ell$ and vector $Y$ the derivative is
$\ell([X,\operatorname{Ad}(s)Y])$, with $X$ the generic image of $W$.
Here $s$ in the formula denotes its generic point.

For a rational character, `jet_character` uses its unit value at the
universal point. Naturality again gives evaluation on both kinds of
points, and multiplicativity gives the derivative as the character's
tangent scalar at $X$ times its value at $s$.
