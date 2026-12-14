# Integral comparison with the p-divisible group

`VirtualTowerInjectionStatement` says that for two abelian schemes over a field,
restriction to the full tower of finite flat p-power torsion is injective after
extending the source Hom group from the integers to the p-adic integers.
The map uses the p-adic module structure on morphisms of towers. The prime
can equal the characteristic of the field.

This is an internal faithfulness lemma for the p-adic part of the virtual
reference construction. The prime-to-characteristic analogue in
`Langlands.AbelianScheme.HomTateInjectiveStatement` uses geometric points.
Here the first level is the whole scheme kernel of multiplication by p,
so isogeny factorization remains applicable in positive characteristic.
No assertion of surjectivity is included.
