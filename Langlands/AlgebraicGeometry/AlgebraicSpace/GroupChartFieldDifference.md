# The field identity component as a chart image

`range_fieldChartDifference` starts with an étale map to a smooth
group scheme over a field. Its image lies in the identity component
and contains the identity. The scheme difference of two chart points
then has image exactly the identity component.

The chart factors through the open field identity component, whose
self-product is connected. The difference of the two unit points
is the unit, so the image of the difference stays in that component.
For the reverse inclusion, intersect the open image of the chart
with its inverse. This is an open neighbourhood of the unit whose
square maps onto the identity component under multiplication by
`identitySet_subset_range_fieldOpenProduct`. The first point and the
inverse of the second point both lie in the chart image. The chart
surjects onto that open image, and its self-product also surjects.
This realizes the product image in the image of the chart difference.

The calculation uses the smooth field identity-component geometry
underlying the description in Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §8.4 after Theorem 3 (printed p. 233, PDF p. 240).
