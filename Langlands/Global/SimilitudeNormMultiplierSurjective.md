# Geometric surjectivity of the norm and multiplier map

Let \(k \subset F \subset E\) be a tower of fields with \(E/k\) finite
separable and \(E/F\) separable quadratic. Let \(B\) be a central simple
algebra over \(E\) with an \(F\)-linear involution extending the quadratic
conjugation. Write \(n\) for the reduced degree of \(B\). The target of the
norm and multiplier map was defined in `SimilitudeRationalNormMultiplier`.

`restrictedNormMultiplierMap_surjective` lifts any target point \((z,c)\)
over an algebraically closed extension \(R/k\). The separable embedding
decomposition identifies the extended center with a product of copies of
\(R\). In each pair of conjugate coordinates \(i,\bar i\) the relation is
\(z_i z_{\bar i}=c^n\). Choose an \(n\)-th root \(y_i\) of \(z_i\) and put
\(y_{\bar i}=c/y_i\). Then \(y^n=z\) and \(y\bar y=c\). The inclusion of the
extended center sends \(y\) to a similitude of multiplier \(c\). Its reduced
norm is \(y^n\) by the scalar formula for the reduced norm.

`restrictedNormMultiplierLift` chooses a preimage by this surjectivity
theorem. `restrictedNormMultiplierLift_spec` states that its norm and
multiplier are the prescribed pair.

`restrictedNormMultiplierHom_surjective` proves surjectivity of the
underlying scheme morphism. For each target scheme point, apply the
chosen lift over the algebraic closure of its residue field. The
point comparison of `SimilitudeNormMultiplierHom` gives the required
scheme point above it.
