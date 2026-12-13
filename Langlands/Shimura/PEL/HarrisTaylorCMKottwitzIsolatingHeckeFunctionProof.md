# Kottwitz's isolating Hecke function on the Harris CM tower

`cmHarrisKottwitzIsolatingHeckeFunction` proves
`CMHarrisKottwitzIsolatingHeckeFunctionStatement` at the small level `U`.
The proof supplies `cmHarrisTowerSemisimpleHeckeModel` from
`HarrisCMTowerSemisimpleHeckeModel` to
`cmHarrisKottwitzIsolatingHeckeFunction_of_heckeModel` from
`HarrisTaylorCMKottwitzHeckeModel`, with the same tower, coefficients, level
and derived-category universes throughout.

Under the division hypothesis, the first theorem gives a family of finite-dimensional
semisimple Hecke modules `B i` over `K`, zero above a common bound. For each place `λ`,
extending scalars to `K_λ` identifies `B i` with the level-fixed vectors `N^i_λ`
of the tower, compatibly with the Hecke action. The reduction applies
`isolatingLevelHeckeElement` over `K` to the finite family through that bound and
the given representation `π_f`. It then uses `finiteAdelicHeckeSupport` to expand
the element in double cosets and bound the exceptional primes. Thus the same
representatives, coefficients and exceptional set work for every `λ`, degree and
choice of derived-category instances.

After scalar extension, the element kills the fixed vectors of each inequivalent
irreducible admissible representation with nonzero Hecke multiplicity. On `N^i_λ`
its composite with a Galois element `γ` has trace equal to the trace of
postcomposition by `γ` on the Hecke multiplicity space of `π_f`. The reduction
also proves finiteness of both spaces. Above the bound both spaces vanish.

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1, pp. 655–656, describes the isolating
function and its good-prime conditions. Section 5, p. 661, uses the resulting
trace identity for Frobenius powers. The formal construction uses a rank-one
operator of trace one on the fixed vectors of `π_f`. The statement requires
trace one and leaves out Kottwitz's additional scalar-action condition.
