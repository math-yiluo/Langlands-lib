# Satake evaluation of a block parabolic constant term

`SatakeBlockConstantTermStatement` evaluates an ambient spherical Hecke test when its normalized
constant term has a finite expansion into products of spherical tests on the Levi blocks.
The evaluation is the sum of the products of the block Satake evaluations, with parameters
restricted to the indices of the blocks.

`satakeBlockConstantTerm` proves the statement for every spherical test.
`sphericalOpenSubgroup_eq_integralGL` identifies the spherical open subgroup with the integral
general linear group, and `orbitalDescentLeviHaar_eq_pi_sphericalHaar` identifies the
normalized Levi Haar measure with the product of the spherical block measures: both give mass
one to the product of the integral block groups.

The proof writes the Satake evaluation as the integral of the test against the spherical
principal series section. It applies the normalized Iwasawa integration formula, using right
invariance under the integral group to integrate out the maximal compact subgroup. The
spherical section factors on the standard parabolic (`satakeBlockSection`), so the upper
radical integration gives the normalized constant term paired with the product of the block
sections. Each summand of the finite expansion is a product of integrable functions of the
separate blocks, hence integrable for the product measure, and Fubini's theorem over the
finite product turns its integral into the product of the block Satake evaluations.
