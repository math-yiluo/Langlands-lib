# Exactness of the three local Fourier transforms on lisse inputs

The module `Langlands.Correspondence.Laumon.LocalFourierExactProof` proves
`LocalFourierExactStatement` ([statement](LocalFourierComparison.md)) as the theorem
`Langlands.Henniart.Laumon.localFourierExact`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Théorème (2.4.3)(i)(a), (ii)(a), (iii)(a),
printed pp. 163–164, proved in (2.5.1), printed p. 165. Let `k` be a finite field, `ℓ ≠ char k` a
prime and `ψ` a nontrivial character of `k` with values in `Q̄_ℓ`. There is one
`LocalFourierSystem` `S`, chosen before the phase and the inputs, such that
`IsLocalFourierExact ℓ ψ φ S` holds for every phase `φ`: for every distinguished triangle
`Triangle.mk a b c` of degree-zero lisse inputs `V₁ → V₂ → V₃ → V₁[1]`, the induced maps
`localFourierStalkMap ℓ ψ φ S a` and `localFourierStalkMap ℓ ψ φ S b` on the unshifted
degree-one local Fourier stalks form a short exact sequence. The first is injective, the second
is surjective, and the range of the first equals the kernel of the second.

## Proof

The theorem `localFourierExactReduction` ([module](LocalFourierExactReduction.md)) proves
`LocalFourierExactReductionStatement`
([statement](LocalFourierExactReductionStatement.md)), that is,
`LocalFourierConcentrationStatement.{u} → LocalFourierExactStatement.{u}`. This is Laumon's
derivation in (2.5.1): the exactness follows from the concentration of the vanishing cycles of
the local Fourier kernels in degree one.

The theorem `localFourierConcentration` ([module](LocalFourierConcentrationProof.md)) proves
`LocalFourierConcentrationStatement` ([statement](LocalFourierComparison.md)), Laumon's
Proposition (2.4.2.2), printed p. 163.

The proof is the single application

```lean
localFourierExactReduction localFourierConcentration
```

Both statements are taken in the same universe `u`. The declaration is in the namespace
`Langlands.Henniart.Laumon`, and the module imports the reduction module and the concentration
proof module. `#print axioms localFourierExact` lists only `propext`, `Classical.choice` and
`Quot.sound`.
