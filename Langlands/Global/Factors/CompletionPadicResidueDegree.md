# The residue degree of a completed embedding of number fields

Module `Langlands.Global.Factors.CompletionPadicResidueDegree`, namespace
`Langlands.Global.CompletionPadic`.

## Result

Let `K / F` be a finite extension of number fields, `v` a finite place of `F` and `w` a finite
place of `K` lying over `v` (`[w.asIdeal.LiesOver v.asIdeal]`). The completions carry the
canonical `p`-adic field packages `padicField v` and `towerPadicField v w`, and
`ClassFieldTheory.Global.RelativeWeilGroup.completionPadicAlgHom v w` is the completed embedding
`F_v → K_w` as a morphism of these packages.

`extensionResidueDegree_completionPadicAlgHom v w` states

```
Weil.Local.extensionResidueDegree (padicField v) (towerPadicField v w)
    (ClassFieldTheory.Global.RelativeWeilGroup.completionPadicAlgHom v w) =
  w.asIdeal.inertiaDeg (𝓞 F)
```

that is, the residue degree `f` of the local extension `K_w / F_v` is the inertia degree
`f(w | v)` of the prime `w` over `v`: the standard identification of the local residue degree
with the global inertia degree, proved here from residue cardinalities.

## Proof

`Weil.Local.extensionResidueCardinality` gives `q_w = q_v ^ f` for the residue cardinalities
of the two packages. `residueCardinality_padicFieldAt` (with `residuePrime_eq v w`) and
`HeckeEulerProduct.residueCardinality_eq`, together with
`topologicalData_eq_canonicalTopologicalData`, identify these cardinalities with the absolute
norms `N(w)` and `N(v)`. Mathlib's `Ideal.absNorm_pow_inertiaDeg` gives
`N(w) = N(v) ^ f(w|v)`. Since `N(v) > 1` (`NumberField.HeightOneSpectrum.one_lt_absNorm`),
`n ↦ N(v) ^ n` is injective (`Nat.pow_right_injective`), so `f = f(w|v)`.

## Use

The lemma is used by `Langlands.Automorphic.WeakInductionAssociationReduction` (Euler
polynomials of induced characters) and by
`Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof` (the local order of a cyclic
norm-kernel character). The second imports this module directly, so its import closure does not
contain `Langlands.Automorphic.WeakInductionAssociationReduction` or the weak automorphic
induction modules that module imports.
