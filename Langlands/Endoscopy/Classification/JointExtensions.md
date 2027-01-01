# Extending all the local factors of one copy

`SimpleLifts.JointExtensions` specifies a reflected place at the distinguished
place and at every supplementary place of a family `T`. For an even orthogonal
assembly `A`, `A.extensions` uses chosen reflections and the regularity in a
Hecke setup. The degree is positive because the first block belongs to the
global sum and both of its dimensions are positive. The supplementary degrees
and kinds agree with the distinguished ones.

For a tuple `a` of connected labels, a `Row` chooses at each place a full label
whose restriction contains the connected label. The choices are elements of
finite sets, so the same full label appears only once at a given place. For
`A.Above a` there is at least one such choice everywhere. The full tests `f`
and `w` are arbitrary. Write $t_v$ for the identity test obtained by projecting
onto the identity component and averaging under the chosen reflection, and
$S$ for the set of all places in the tuple, including the distinguished one.
Then `JointExtensions.sum` proves

$$
\sum_{k\in\mathrm{Row}(a)} \Theta_{k_0}(f)
   \prod_{v\in T.V}\Theta_{k_v}(w_v)
 = 2^{|S|}\prod_{v\in S}\Theta_{a_v}(t_v|_{G_v^\circ}).
$$

This is a finite product of `ReflectedPlace.sum`. The proof factors the sum
over the supplementary choices with `Fintype.prod_sum`, separates the first
factor, and counts `Option T.V` to obtain the power of two.

`JointExtensions.copy` assumes `LateTensorFactorStatement`, total
disconnectedness at finite places, second countability of the indicated local
groups, trivial outside coordinate on each single-place subgroup, and trace
class for the copy operators on all tensor tests. The place conditions follow
from the outside hypothesis and the Hecke setup. The tensor factorization
supplies a tuple of factors in the copy and one complex scalar $b$ for every
test. `CopyFactor.above` supplies the required extensions. On the tensor of the
averaged tests, the character of this copy therefore equals the row sum above
multiplied by $b/2^{|S|}$. This calculation does not impose a sign on $b$ or
include the global multiplicity of the copy.
