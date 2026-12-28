# Central shifts and the remaining volume ratio

For the products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, this module separates the central characters in the
normalization of the ordinary terms of a stable sum. It also gives
an exact criterion for the remaining measure factor. No restriction
on the number of components is used.

The lifts \(L\) in a regular normalization are geometrically conjugate
at every place. By regularity and the local shift construction they
all have one tuple \(u\) of offsets, `centralOffset`. For a measured
tuple \(y\) representing a member of the same class, one can transport
the given measure by conjugation and central translation. If the
translation is \(z\), equivariance gives
\(\operatorname{offsets}(y)=zu\). Thus `move_offset` produces the
transport with prescribed shift \(u^{-1}\operatorname{offsets}(y)\).
`pointShift` gives its local part directly from the measured point.

Choose any local reference measures \(n_i(q)\) at the measured
indices. `shifted` combines them with `pointShift`. For an allowed
tuple \(p\), let \(v(p)\) be the positive scale of the product of the
reference measures relative to the transported measure. `volumeScale`
and `volumeUnit` express it as a nonnegative real and a complex unit,
respectively. The scale can be read on a single set of finite positive
mass. Such a set exists by sigma finiteness and nonvanishing.

Write \(a\) for the common ratio of the original lifts and \(q_i(p)\)
for the chosen measured indices. `ratio_exact` computes the product
ratio as
\[
  \zeta_V(u^{-1})^{-1} a\,v(p)
  \prod_i \operatorname{weight}_i(q_i(p)).
\]
The proof transports the orbital ratio, applies the scaling formula
for the product of local measures, and separates the character of
the tuple into its local characters.

`factors_iff_constant` cancels the nonzero local factors. For these
fixed reference measures and shifts, factorization up to a common
scalar holds exactly when \(v(p)\) is constant on the class. A
common mass ratio, tested on one set for each tuple, therefore
suffices for `LocalNormalization.Matches`. The criterion leaves
constancy of the volume scale to be checked for the specific measure
convention in use.
