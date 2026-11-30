# Twisted trace of a split tensor test

`Langlands.BaseChange.splitTensorTwistedTrace` proves
`Langlands.BaseChange.SplitTensorTwistedTraceStatement` at both universe
parameters `uF` and `uV`.
[Statement](SplitTensorTwistedTraceStatement.md)

For a nonarchimedean local field `F`, a representation `ρ` of `GL_n(F)`
and a family `ψ` of Schwartz–Bruhat functions indexed by `Fin (m + 1)`,
the twisted trace of `splitTensorRep ρ` against the forward shift
`splitTensorShift V (m + 1)` on a test `φ` equal to the split tensor of
`ψ` is the ordinary trace of `ρ` on `convolutionProduct μF ψ`. The proof
transports the problem along the coordinate isomorphism of
`GL_n(F^{m+1})` with the product group `Fin (m + 1) → GL_n(F)`. It then
applies the cyclic trace identity for external tensor powers on that
product.

## Setting

Write `G = GeneralLinear n F`, `GE = GeneralLinear n (Fin (m + 1) → F)`
and `κ = splitGLCoordinates F n (m + 1)`, the continuous group isomorphism
`GE ≃ₜ* (Fin (m + 1) → G)` whose `i`-th coordinate applies the `i`-th
evaluation `F^{m+1} → F` to every matrix entry (`splitGLCoordinates_apply`).
Both groups carry their Borel σ-algebras, as in the statement. On `G` the
proof uses the Hausdorff, locally compact, totally disconnected and second
countable instances of `LocalFieldTopology`. On `GE` it obtains the
Hausdorff, locally compact and totally disconnected instances by transport
along `κ`. These classes are propositions, so the transported instances
agree with those fixed in the statement. The product group
`Fin (m + 1) → G` carries the product topology and the product
σ-algebra. Second countability of `G` supplies, through Mathlib's
`Pi.borelSpace`, the Borel-space instance on `Fin (m + 1) → G` used by
`twistedDistribution_comp_equiv`. It is also a hypothesis of
`cyclicExternalTensorTrace`.

Put `π = FiniteTensor.external (fun _ : Fin (m + 1) => ρ)`, the external
tensor power, a representation of the product group on the same tensor
power of `V`, admissible by `FiniteTensor.isAdmissible_external`. Put
`A = (splitTensorShift V (m + 1)).toLinearMap`.

## Steps

1. *The representation.* `splitTensorRep ρ = π.comp κ.toMonoidHom`. Both
   sides are monoid homomorphisms into linear endomorphisms of a tensor
   power, so it suffices to compare them on each group element and pure
   tensor (`PiTensorProduct.ext`, `MultilinearMap.ext`). By
   `splitTensorRep_tprod`, `FiniteTensor.external_tprod` and
   `splitGLCoordinates_apply`, both send `⊗ᵢ vᵢ` to `⊗ᵢ ρ(κ(g)ᵢ) vᵢ`.
2. *The measure.* Under the hypothesis `IsSplitProductHaar μF μE`,
   `splitGLCoordinates_measurePreserving` shows that `κ` carries `μE` to
   the product measure `Measure.pi (fun _ => μF)`. Hence the image of `μE`
   under `κ` is that product measure.
3. *The test function.* The pullback of `φ` along the homeomorphism
   `κ⁻¹` is `SchwartzBruhat.piTensor ψ`. At a point `x` of the product
   group, the hypothesis on `φ` and `splitTensor_apply` give
   `φ(κ⁻¹ x) = ∏ᵢ ψᵢ(κ(κ⁻¹ x)ᵢ) = ∏ᵢ ψᵢ(xᵢ)`, which is
   `SchwartzBruhat.piTensor_apply`.
4. *Transport.* After rewriting the admissibility witness `hTensor` along
   step 1, `twistedDistribution_comp_equiv` applied to `κ`, `μE`, `π` and
   `A` identifies the twisted distribution of `π.comp κ.toMonoidHom` at
   `μE` and `φ` with the twisted distribution of `π` at the image measure
   and the pulled-back test. Steps 2 and 3 turn this into the twisted
   distribution of `π` at `Measure.pi (fun _ => μF)` on
   `SchwartzBruhat.piTensor ψ`, with the same endomorphism `A`.
5. *The cyclic trace.* By definition `splitTensorShift V (m + 1)` is
   `PiTensorProduct.reindex` along `(finRotate (m + 1)).symm`, which is the
   shift in `CyclicExternalTensorTraceStatement`. The theorem
   `cyclicExternalTensorTrace`, applied to `G`, `μF`, `ρ`, `m` and `ψ`,
   equates that twisted distribution with
   `Character.distribution μF ρ hρ (convolutionProduct μF ψ)`. Composing
   with step 4 gives the statement.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
