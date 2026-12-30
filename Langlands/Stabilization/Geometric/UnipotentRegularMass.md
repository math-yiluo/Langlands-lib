# Descent of normalized regular transfer factors

This is an auxiliary calculation for the regular orbital comparison
underlying Arthur, *A stable trace formula I*, §1, pp. 17–19, and its
use in the change of places in §10, pp. 139–140. It relates the full
factors of `TransferRow` to pointwise identities in normalized coordinates.

For a regular row `q` of a `PlaceMatching` and an ambient coefficient
function $\Delta$ on rational class labels, `Alignment` requires a map
on the source points that identifies matching points precisely up to
rational conjugacy and reaches every label with nonzero coefficient.
The normalized source orbital integral has multiplier $k_p$, the target
multiplier is $t$, and the change of transfer normalization is $r$.
The assumed pointwise factor identity on matching points is
$$t\,\Delta_q(p) k_p = r\,\Delta(\pi(p)).$$
The fields impose no compatibility on points outside the matching locus.

`Alignment.mass` first uses uniqueness and coverage of the rational
transversal to pass from these conditions on points to an injective
map on representatives covering the support. Its fibre sums have at most
one term. In classical coordinates the target multiplier acquires the
target half-discriminant and the source multiplier divides by the source
half-discriminant. Their cancellation against the full factor uses
positivity of both weights.

`apply_of_mass` proves that the summand in the ambient sum is supported
on the finite image and then regroups by class. `Alignment.finite` applies
this to a normalized source orbital descent formula. `infinite_mass`
multiplies the individual mass identities, using `product_mass` for
simultaneous fibres. `Alignment.infinite` requires descent of the joint
orbital integral with the product multiplier, and uses the resulting
single sum over tuples. Neither the ambient test nor its orbital integral
is required to be a product at infinity.

The rational orbit hypotheses, the normalized factor identity and the
orbital descent formula are separate inputs. This calculation does not
establish geometric descent for arbitrary transfer data.
