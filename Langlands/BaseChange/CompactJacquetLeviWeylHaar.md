# Compatible Haar measures for the Levi slope Weyl integral

The Haar measure of the block Levi gives volume one to the product of the
standard maximal compact subgroups. In block coordinates this is the product
of the spherical Haar measures. The Levi torus of a regular point and its
left quotient identify with the corresponding products of block tori and
block quotients.

`compactJacquetLeviWeylHaar` takes an ambient-regular Levi element with a
specified centralizer torus and an arbitrary Haar measure on each block
centralizer. It produces compatible block quotient measures together with
compatible Levi torus and Levi quotient measures. Under the product
identifications, the Levi measures push forward to the products of their
block counterparts. These choices give the Weyl formula of
`compactJacquetLeviWeylIntegral` for every complex function integrable on
the torus region, including almost-everywhere integrability in the quotient
coordinates and the bound on the integral of the absolute value of the
weighted inner integral.

The proof uses closedness and unimodularity of the centralizer tori to obtain
the block quotient measures. `exists_compatible_piLeftQuotient` gives
compatibility of the product measures on the Levi. The torus measure
identity follows by mapping the Levi torus and the product of the block
tori into the Levi and using injectivity of pushforward along a measurable
embedding. Restriction to regular block torus points preserves sigma
finiteness. `ordinaryWeylHaarLocalPushforwards` supplies the ordinary local
Weyl pushforwards, so the region formula applies with the spherical group
measures.

The chamber geometry comes from Laurent Clozel, *The fundamental lemma for
stable base change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 259–262.
The Haar specialization follows from the Library's product quotient measure
formula and ordinary Weyl integration on the blocks.
