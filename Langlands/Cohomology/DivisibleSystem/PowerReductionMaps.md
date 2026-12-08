# Functorial comparisons for systems of intermediate powers

`refinedPowerWhiskerIso` compares the result of applying a
cokernel-preserving additive functor to the intermediate quotients with the
quotients of the image system. The functor must send multiplication by each
power of the original scalar to multiplication by the corresponding power
of the new scalar. The stage isomorphism is preservation of the cokernel
followed by this identification of scalar multiplication. Its compatibility
with the quotient arrows proves naturality in the stage and in the system.

`refinedPowerLimitIso_hom_eq_limMap` identifies the coinitial comparison of
limits with the map induced by the quotient arrows. To check this, compose
with its inverse and project to each original stage \(n\). The composite
from the intermediate quotient at exponent \(r(n)\) is the original
transition from stage \(r(n)\) to stage \(n\). The limit cone identifies
this composite with its leg at \(n\). This argument also applies after an
arbitrary functor on the coefficient category.
