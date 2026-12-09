# Haar measure on a refined unipotent radical

Let \(F\) be a nonarchimedean local field, \(B\) an ordered block shape and \(S\)
a refinement of its blocks. Give every unipotent radical the Haar measure for
which its intersection with the standard maximal compact has volume one.
The map \((v,u)\mapsto B.\mathrm{leviEmbedding}(v)u\) is a homeomorphism
from the product of the inner block radicals and the outer radical onto the
flattened radical. The theorem `refinementRadicalHaar` states that it sends
the product of those normalized measures to the normalized flattened measure.

The chart restricts the parabolic product coordinates to the inverse image of
the product radical in the Levi. The equality `flattenedUnipotentComparison`
then identifies this inverse image with the flattened radical. In product
coordinates, left translation acts by left translation on the Levi parameter
and by a translation on each outer radical fibre. Product-measure invariance
gives left invariance of the pushforward. The homeomorphism gives finiteness
on compact sets and positivity on nonempty open sets. By
`leviEmbedding_mul_mem_integralGL_iff`, the integral part of the flattened
radical pulls back to the product of the integral parts. Its product measure
is one, so uniqueness of Haar measure gives the comparison.
