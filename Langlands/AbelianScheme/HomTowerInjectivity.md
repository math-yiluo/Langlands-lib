# Injectivity on Hom groups after passage to the p-divisible group

For abelian schemes over a field, `homTowerMap` extends restriction of homomorphisms to the p-divisible group by linearity over the p-adic integers. `homTowerMap_injective` proves injectivity for every prime, including the characteristic of the field.

The separation argument follows `homTateInjective` with a different divisibility test. If an integral homomorphism acts trivially at the first level, then it kills the scheme-theoretic kernel of multiplication by the prime. Multiplication is an isogeny, so the homomorphism factors through it. Thus the original homomorphism is divisible by the prime. For a tensor with p-adic coefficients, choose an integral representative modulo the prime. Divisible tower maps vanish at the first level, hence `homTowerMap_dvd_prime` detects divisibility of the tensor.

Multiplication by the prime is injective on tower morphisms. Repeated division therefore shows that a kernel element is divisible by every power of the prime. The integral Hom group is free by `homFiniteFreeField`. In a basis after extension to the p-adic integers every coefficient vanishes modulo every power, which proves injectivity.
