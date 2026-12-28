# Stable orbital values indexed by distinct local projections

For the global stable products in Arthur, *A stable trace formula III*,
§3, pp. 39–41, this module relates local regular sums to the stable
quotient on the central height domain. It allows multiple components.

Assume coverage of regular classes by the measured places. For each
local projection set, `projectionRows` takes the ordinary sum with
weights determined by the Haar references and central offsets.
The sum is independent of the global extension used to read it,
by `localSum_eq`. `joint_iff_support` identifies the condition `Joint`
on the local labels with the condition that the whole product of the
row supports lies in the height domain. For the forward implication
use the global class supplied by the projection equivalence and
admissibility of every choice of its ordinary factors. Conversely,
select one term at each place.

Suppose the Haar family satisfies `OnLifts` for the regular
normalization of the distribution basis. Use `HaarFamily.factors`
to choose the scalar `multiplier` at each global class. The linear
map `table` reads the corresponding scaled stable sum at each joint
tuple via `projectionEquiv`, with zero elsewhere. Reading it on the
projections of each global class proves injectivity.

For the span of products with one special place, assume the
central embedding and the stated splitting condition. `table_span`
identifies the table on joint tuples with the tensor of the local
rows evaluated on the full representative. This follows by
reindexing at the unique global extension and using the diagonal
stable sum calculation. `span_eq_iff` therefore tests equality of
stable classes by the tensor values on joint tuples.

Given filters on the local projection sets and geometric linear
functionals at those filters, `projectionGerm` applies the product
functional to the germ of `table`. Equality of these tables
eventually implies equality of the functional values. If `Joint`
holds eventually, `projectionGerm_apply` evaluates the functional
on the span by the product of the local distributions. Indeed, the
tables agree as germs by `table_span`, and the measured product
formula applies. `eventually_joint` gives a sufficient condition
using one term of each varying row at the corresponding local
height of a fixed point. Identification with a separately specified
singular stable distribution would require an additional comparison.
