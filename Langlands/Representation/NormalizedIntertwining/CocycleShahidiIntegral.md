# The two-block weak integral in Shahidi's induced representations

Let `π₀`, `π₁` be smooth representations of `GL_m(F)` and `GL_n(F)` with central characters
`ω₀`, `ω₁`. The Library has two models of the induction of `π₀ ⊗ π₁` to `GL_(m+n)(F)`:

- the normalized two-block induction `induced T₀ B₀ π a` of the module
  `NormalizedIntertwining/Basic`, with the blocks `π = twoBlockFactors π₀ π₁` and a
  parameter `a : Fin 2 → ℂ`. Its intertwining integral `IsIntertwiningIntegral` uses the
  signed lift of the block swap.
- Shahidi's source induction `I(z, π₀ ⊗ π₁)` (module `Shahidi/Induction`), on which
  Shahidi's unsigned intertwining integral `Shahidi.HasIntertwiningIntegral` is defined.

On the balanced parameter line `balancedTwoBlockParameter z = (z/2, -z/2)`, the
equivalences `balancedShahidiSourceEquiv` and `balancedShahidiTargetEquiv` (module
`CocycleShahidiSource`) identify the two models.

## Results

- `signedIntertwiningIntegral_to_shahidi`: let `ν` be a σ-finite additive Haar measure and
  `A` the convergent signed intertwiner at the balanced parameter of `z`
  (`IsIntertwiningIntegral` for the measure `ν`). Then, for every vector `f`, the
  Shahidi section of `f` has Shahidi's weak intertwining integral with respect to the
  product measure `rectangularMeasure ν n m`. Its value at `g` is
  `ω₀(-1)^(-n) pairFlip⁻¹ (A f)(g)`, with `A f` read in Shahidi's target induction.
- The private helpers `leviTensor_zero`, `shahidiUntwistedLeviEquiv` and
  `hasIntegral_shahidiPair` transport weak integrals from the embedded inducing
  representation to Shahidi's pair representation.

## Proof

The weak integral of the signed intertwiner on two blocks is
`intertwiningIntegral_twoBlocks` (module `CocycleAdjacentTwoBlock`). The coefficient
equivalence of the balanced line maps it to a weak integral for Shahidi's pair
representation. Smooth linear tests are unchanged by the transport from the embedded
Levi factor and by removing the unramified twist, whose kernel is open. The factor
`ω₀(-1)^(-n)` undoes the sign of the lift on the first inducing block. On the output the
coefficient equivalences identify the reindexing of the tensor factors with Shahidi's
tensor flip `pairFlip`.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984), 67–111, printed page 72, (0.1): the intertwining
integral `A(s, π, w_(m,n))` used in the definition (0.3) of the local coefficient.
