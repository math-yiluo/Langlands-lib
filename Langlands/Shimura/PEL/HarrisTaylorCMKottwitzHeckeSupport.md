# Finite double-coset support for the Harris CM Hecke algebra

`FiniteAdelicHeckeSupportStatement` applies to the compact open level of the
finite adelic similitude group of a finite rational algebra with involution.
It expresses each level Hecke element over a commutative ring as a finite sum
of group double cosets. It also gives one finite set of rational primes
outside which every representative has its local component in the image
of the level.

`exists_levelHeckeCombination` takes the finitely supported coordinates in
`LevelHecke.heckeAlgebraBasis`. It chooses one group representative for each
double coset. The quotient map recovers the original coset from the
representative, so the representatives are distinct. The coordinates then
give the coefficients of `levelHeckeCombination` on the finite set of
representatives.

`finiteAdelicHeckeSupport` uses
`AlgebraInvolution.eventually_finiteLocalMap_mem_map` on this finite set. The
finite intersection of the cofinite sets of places gives a single cofinite
set for the sum. The map sending a finite place of `ℚ` to its prime gives the
finite exceptional set of natural numbers. The local image condition gives
the support clause of `IsCMHarrisKottwitzIsolatingHeckeDatum`. At a prime
where the level is a product with its local factor, the condition yields the
local Hecke unit of Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §1, condition (c),
p. 656.
