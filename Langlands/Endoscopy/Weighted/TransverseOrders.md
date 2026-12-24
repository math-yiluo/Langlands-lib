# From product orders to a transverse pair

For the Levi root set \(M\), `ToralPoint.TransverseOrders` asks that
the product of the root evaluations in \(M\) have valuation zero and
the product over its complement have valuation two. These are the
toral orders in Halleck-Dubé, Lemma 16.22, pp. 160–161, equation
(16.4.4) and the beginning of Step 1. The discriminant in the Levi
combines the discriminant for \(M'\) and twice the inner resultant
order. Both signs occur in the complementary product, giving twice
the outer resultant order. The Lean hypotheses are on these products
at a chosen toral representative.

For integral evaluations, `ToralPoint.unit_of_productOn` proves that
order zero forces each factor to have order zero. This gives
`ToralPoint.unitOutside_iff` for any complementary product. For an
ordinary induction with root sets \(S\subseteq M\), the Levi reflections
preserve \(M\) because they preserve the defining cocharacter.
Projecting the parameter to \(M\) and invoking regular reduction there,
`RootInduction.unramified_of_order_zero` puts every evaluation in the
inertia fixed field. This uses equal prime characteristic prime to
the ambient Weyl order and the unramified action on the parameter.

`RootInduction.transverse_of_orders` now finds a root \(i\) outside \(M\)
with `ToralPoint.Transverse` relative to \(S\). Indeed the complementary
product has a nonunit factor. Its opposite has the same valuation and
must also lie outside \(M\). Each has valuation at least one by the value
group of the inertia fixed field. Deleting these two distinct factors
leaves a product of nonnegative order. The total order forces each of
the two valuations to equal one and the remaining order to be zero.
All other roots have unit evaluation, using the Levi product for those
in \(M\).
