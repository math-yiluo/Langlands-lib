# Recovering a coefficient row from local maps on the density tensor

This is a conditional inversion step for Arthur, *A stable trace formula I*,
§3, pp. 38–39 and §6, pp. 88–89, especially Proposition 6.4 and (6.6).
It uses the represented inducing Levi and the ordinary trace of a pair
with a two-sided compact-finite outer index and unrestricted middle index.

For a fixed `FibreInversion`, `MatchesTensor` asks for local linear maps
from continuous coefficients on the local height kernels to local source
tests, varying with height. Their chosen traces must give the prescribed
local functionals almost everywhere. Each branch must satisfy domination
at the inducing Levi and admit a measure-preserving map of heights under
which its limiting density agrees almost everywhere with the contraction
of the given tensor against the transferred stable evaluations of the
same local tests. The map of heights need not be invertible. These are
substantive comparison hypotheses.

`contract_sum` applies the local inverses to pure tensors and uses tensor
extensionality. `row_of_density` pulls the limiting density back using its
integrability and the pushforward measure identity. Thus `on_tensor` can
move the finite sum of rows inside the integral and use `contract_sum`.
Only scalar integrability is needed.

`inversion_from_pairs` extends an identity on generators to their span
by linearity. Interpolate on the union of all coefficient supports and the
chosen class. This recovers the weighted sum against any function of the
representation. Point indicators give equality of finitely supported
rows with the unit row, and invariant weighted characters give equality
on every ambient test by the compound branch comparison.

`inversion_of_local_matching` uses a `LevelModel` and a measurable section
of the joint height quotient. For each pair, `MatchesTensor` is imposed
on the intrinsic ordinary density tensor with local middle kernel moments.
The measure formula for the section and `trace_tensor` turn `on_tensor`
into the identity on generators. The result still requires the level and
branch data including the local inverses, and the indicated matching. It
does not prove their existence for general groups.
