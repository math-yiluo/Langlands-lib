# The Picard identity component of a proper semistable curve is semiabelian

`Langlands.AbelianScheme.semistablePicardZeroSemiabelian` proves
`Langlands.AbelianScheme.SemistablePicardZeroSemiabelianStatement` in
universe `u`. For a proper semistable curve `X` over an algebraically
closed field `k` and a Picard identity component `P`, it takes `H = P`
with the identity map and gives a `SplitSemiabelianPresentation` of `P`.
[Statement](SemistablePicardZeroSemiabelianStatement.md)

The Lean proof applies `semistablePicardZeroSemiabelianReduction` to
three theorems.

- `semistableNormalization` supplies the smooth proper normalization
  components, the paired rational branches over each node, and the
  equalizer on sections of the structure sheaf.
  [Normalization](SemistableNormalizationProof.md)
- `nodalPicardKernel` constructs a universal line bundle class on the
  product of `X` with a split torus. Its pullbacks classify the line
  bundles whose restrictions to the normalization come from the
  parameter scheme, up to twisting by a line bundle from that scheme.
  [Torus family](NodalPicardKernelProof.md)
- `nodalPicardLocalLift` lifts families of line bundles from the
  normalization Zariski locally on the parameter scheme.
  [Local lifting](NodalPicardLocalLiftProof.md)

The reduction uses the componentwise pullbacks of a universal line bundle
on `X ×_k P` to define the quotient homomorphism from `P` to the product of
the component Jacobians. It identifies the scheme-theoretic kernel with
the split torus using the universal torus family on test schemes. It lifts
the universal point of the product of Jacobians locally and uses
connectedness of that product to place the classes of those lifts in `P`.
The resulting local sections give surjectivity and, together with the
smooth kernel, smoothness of the quotient map.
[Normalization sequence](SemistablePicardZeroSemiabelianReduction.md)

This realizes the normalization sequence of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §9.2, Example 8 and its proof, printed
pp. 246–247, registered as `bosch-lutkebohmert-raynaud-1990-neron-models`.
