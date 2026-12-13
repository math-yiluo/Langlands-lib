# Stable matching over independent local extensions

This is the ambient product step for the similitude comparison in Clozel
(1990), §6.1, pp. 282–285. Each factor may have its own relative cyclic
extension. The groups, automorphism, multiplier homomorphisms and fibres
are defined coordinatewise. We use the product of the normalized Haar
measures in each case.

`RelativeProduct.ordinary` and `RelativeProduct.twisted` combine the two
families at each regular base point using `ChartOrbitalFamily.product`.
Stable conjugacy preserves the ordinary multiplier on the entire fibre.
If all local twisted representatives have prescribed multipliers, projecting
a product representative to each coordinate gives the prescribed tuple.

`RelativeProduct.matching` assumes the local regular matching theorem for
norm pairs and equality of the two sums of products of Satake transforms
on tuples of unramified characters, with the upper characters pulled back
by the torus norms. Linearity expands each stable sum. The product integral
formula evaluates each tensor, and `stable_prod_of_core` compares the two
resulting finite sums. This step takes the character identity as a hypothesis.
