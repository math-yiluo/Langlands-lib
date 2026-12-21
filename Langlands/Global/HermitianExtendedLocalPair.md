# Local absolute continuity of two finite coordinates

`finiteBlockPair` keeps the diagonal block and the first hyperbolic
coordinate of a vector over the finite adeles. For a normalized family on
a nonempty diagonal block over a simple rational division algebra, with
involution of the second kind and invertible symmetric diagonal entries,
`IsNormalizedPlaneFamily.ae_local_pair` transfers any almost everywhere
property of this pair for product additive Haar measure to each finite
fiber inside a rectangle $T\times K\times U$.

Here $T$ is nonempty compact open, $U$ is a compact open additive subgroup
and $K\subseteq U$ is compact. Relative to a fixed reference block, every
block in $T$ must have a level difference in the image of $U$ under the
hyperbolic linear map at each point of $K$.

The proof adapts `WeightedPair` and `HermitianLocalPair` to two different
coordinate spaces. Weight the adelic measure by the real part of a
nonnegative rectangle test. By `IsPlaneKernelLimit.scale_extendedRectangle`,
restricting the second coordinate to any clopen set leaves a first marginal
proportional to Haar measure restricted to $T$. Uniqueness of finite
measures on the generating clopen rectangles gives a product formula for
the weighted distribution after multiplication by the Haar mass of $T$.
The second marginal is absolutely continuous by
`IsNormalizedPlaneFamily.absolutelyContinuous_middle`, so the product
property holds almost everywhere where the weight is positive.

For a given level choose a smooth compactly supported function positive at
a point in its real chart. Its positive set has positive real fiber measure.
Restricting to that summand of the adelic measure and applying Fubini gives
the assertion for the finite fiber.
