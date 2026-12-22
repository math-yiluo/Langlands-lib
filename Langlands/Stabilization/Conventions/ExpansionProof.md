# Proof of the trivial-twist comparison for geometric and endoscopic sums

`Langlands.Stabilization.Conventions.trivialTwistExpansion` proves
[`TrivialTwistExpansionStatement`](ExpansionStatement.md). It is the
instance

```lean
theorem trivialTwistExpansion : TrivialTwistExpansionStatement.{u,v,w,r} :=
  expansion_of_comparison mwArthurCoefficient
```

The theorem `expansion_of_comparison` derives the statement from the
[global coefficient comparison](../Coefficient/Comparison.md)
`MWArthurCoefficientStatement`, taken as a hypothesis `cmp`, and
[`mwArthurCoefficient`](../Coefficient/ComparisonProof.md) proves that
comparison. The module also proves the corollary
`trivialTwistGeometricForms` on the residual and endoscopic geometric
forms, described in the last section.

The issue for the geometric recursion is that a
`GlobalStandardEndoscopicDatum` specifies local triviality of the
secondary class. Its cocycle need not be the constant function $1$.

## The two indices

In `untwisted_action`, write an element of the split lattice as the
image of a character. The equation for `GlobalData.twist` with twisting
matrix $1$ identifies the evaluations of this character and its pullback
at every point of the centre. Every complex character of the split
lattice gives such an evaluation, by pulling back along `splitMap` and
using `CentreModel.eval`. These characters separate the lattice points.
Indeed `separate` applies powers of $2$ to each integral basis coordinate
and uses strict monotonicity on $\mathbb R$. The induced lattice action
is therefore the identity. [`arthurDeterminant`](../Coefficient/ArthurDeterminantProof.md)
gives surjectivity of the restriction defining the first index.

The connected centralizer argument of
[`StandardOutKernelProof`](../../Endoscopy/Data/StandardOutKernelProof.md)
works with the same twisting matrix for every secondary cocycle.
`mem_dual_of_commute_untwisted` replaces $s$ by an elliptic element with
the same centralizer and uses the compact subgroup containing the
replacement. Every element of the ambient dual group commuting with the
connected centralizer belongs to it. For an automorphism acting as conjugation by $h$ in the
endoscopic dual group, apply this to the automorphism multiplied on
the left by $h^{-1}$. Thus `kernel_untwisted` identifies the kernel
with the endoscopic dual group. The relative index `centralDefect`
is one. `weight_eq` applies the equality criterion of
`MWArthurCoefficientStatement` to these two facts.

## From weights to distributions

The first part of `expansion_of_comparison` applies function
extensionality to the rational weights on the proper representatives.
Applying `withEllipticWeights C` to equal functions gives equal
families, hence equal proper sums and all the stated coordinates.

For evaluation, `eval_part` expands the linear combination on the
support of `lowerFibre`. Evaluation commutes with the finite sum and
with both scalar multiplications. The defining property of the fibre
specifies the image of each stable index. `MatchesBasis` at the given
matching tests converts the corresponding basis vector evaluated on
$f$ to the stable basis distribution evaluated on $g_e$. This keeps the
original multiplicity of every index in the sum.

For the second part, `TransferSystem.transferValue_eq` allows any
matching representative for a transfer-invariant form. Multiplying by
the common weight identifies individual summands. Summing first over
all data and then over `proper` gives the two sum identities. Applying
$x\mapsto I(f)-x$ and $x\mapsto x+\varepsilon(G)(I(f)-x)$ to the
proper-sum equality gives the stable and endoscopic identities. Here
$\varepsilon(G)$ is $1$ when the distinguished index `T.self` is
present (`some`) and $0$ when it is `none`, as in
`T.self.elim 0 (fun _ => I f - x)`.

## Summing the semisimple parts

`trivialTwistGeometricForms` applies the first conjunct of
`trivialTwistExpansion` in both ranges of [GeometricForms](../Geometric/GeometricForms.md)
(Arthur, *A stable trace formula I*, §7, pp. 95–97, (7.5)–(7.6), with
MW's proper transfer weights as in VI.5.2 and VI.5.4, pp. 694 and 696).
By function extensionality the two `properSum` families coincide.
Applying `finsum` to the equality of the evaluations in every part gives
$P=\sum_p^{\mathrm{fin}}\mathrm{transferredPart}(p)$ for the common
`blockSum` on matching tests. The invariant input $I$ remains the same
by definition. Thus `residualForm` is $I-P$ in the quasi-split case and
`endoscopicForm` is $I$ there and $P$ otherwise. These are identities of
the defined forms, independent of the separate local finiteness and
stability assertions.
