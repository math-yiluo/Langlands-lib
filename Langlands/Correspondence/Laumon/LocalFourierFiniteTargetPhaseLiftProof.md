# The phase at infinity of the transform at the origin, as a lisse lift

The module `Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLiftProof` proves
`LocalFourierFiniteTargetPhaseLiftStatement` ([statement](LocalFourierFiniteTargetPhaseLift.md))
as the theorem `Langlands.Henniart.Laumon.localFourierFiniteTargetPhaseLift`, in the universes
`u`, `v`, `w` of the statement.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2) and Proposition (2.3.2.1) (iii),
printed pp. 159–160, together with Lemme (2.4.2.1) (ii), printed p. 162. Let `k` be a finite
field, `ℓ ≠ char k` a prime, `ψ ≠ 1` an additive character, `S` a compatible system and `K` a
functor to bounded constructible complexes on the affine line. Assume that every `K X` has
perverse Weil realization and that the stalk at the origin `0'` of its transform `𝓕ψ(K X)`
vanishes. Then `X ↦ 𝓗⁻¹(𝓕ψ(K X))|η₀` is a lisse lift (`IsLocalFourierLisseLift`) of the local
Fourier transform `F^(∞,0')` on the inputs `X ↦ 𝓗⁻¹(K X)|η_∞`: the degree `-1` stalks are
identified with the local transforms, equivariantly and naturally in `X`.

## Proof

The theorem `localFourierFiniteTargetPhaseReduction`
([module](LocalFourierFiniteTargetPhaseReduction.md)) proves
`LocalFourierFiniteTargetPhaseReductionStatement`
([statement](LocalFourierFiniteTargetPhaseInputs.md)): four statements together imply
`LocalFourierFiniteTargetPhaseLiftStatement`. The proof applies it to the Library theorems
proving these four statements, in the order of its hypotheses.

| Statement | Statement page | Theorem | Proof module |
| --- | --- | --- | --- |
| `FourierFiniteVanishingCyclesStatement` | [FourierFiniteCycles](FourierFiniteCycles.md) | `fourierFiniteVanishingCycles` | [FourierFiniteCyclesProof](FourierFiniteCyclesProof.md) |
| `FiniteTargetOriginMonodromyStatement` | [LocalFourierFiniteTargetPhaseInputs](LocalFourierFiniteTargetPhaseInputs.md) | `finiteTargetOriginMonodromy` | [FiniteTargetOriginMonodromyProof](FiniteTargetOriginMonodromyProof.md) |
| `LocalFourierInfinityZeroNaturalStalkStatement` | [LocalFourierFiniteTargetPhaseInputs](LocalFourierFiniteTargetPhaseInputs.md) | `localFourierInfinityZeroNaturalStalk` | [LocalFourierInfinityZeroNaturalStalkProof](LocalFourierInfinityZeroNaturalStalkProof.md) |
| `CurvePerverseInfinityRepresentativeStatement` | [LocalFourierFiniteTargetPhaseInputs](LocalFourierFiniteTargetPhaseInputs.md) | `curvePerverseInfinityRepresentative` | [CurvePerverseInfinityRepresentativeProof](CurvePerverseInfinityRepresentativeProof.md) |

In words, the inputs are:

- the comparison of the vanishing cycles of the transform at a finite target point with the
  vanishing cycles of the shifted extended kernel at `(∞, s̄)` (Laumon, Proposition (2.3.2.1)
  and the exact sequence of (2.3.2), pp. 159–160; SGA 7 XIII (2.1.7.1)), used at the origin;
- the natural identification of the monodromy representation of `(𝓗ⁿ M)|η₀` with the stalk at
  `s̄` of the nearby cycles on the henselian trait at the origin, intertwining the monodromy
  with the arithmetic Galois action (SGA 7 XIII (2.1.4); Laumon, (2.3.2), p. 159);
- Lemme (2.4.2.1) (ii) at the stalk, naturally: degree `-1` of the stalk at `(∞, s̄)` of the
  vanishing cycles of the shifted extended kernel of `K` is `F^(∞,0')(V)` for a representative
  `L(q)^* K ≅ V[1]` (Laumon, p. 162; SGA 7 XIII (2.1.7.2));
- the natural representative at infinity of a perverse family: the restriction of `K` to `η_∞`
  is naturally `𝓗⁻¹(K)|η_∞` placed in degree zero and shifted by `[1]` (Laumon, (2.4.2),
  pp. 160–162; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), p. 102).

The proof is the single application

```lean
localFourierFiniteTargetPhaseReduction fourierFiniteVanishingCycles
  finiteTargetOriginMonodromy localFourierInfinityZeroNaturalStalk
  curvePerverseInfinityRepresentative
```

All declarations are in the namespace `Langlands.Henniart.Laumon`, and the module imports the
reduction and the four proof modules. A Lake build of the module reports no errors or
warnings, and `#print axioms localFourierFiniteTargetPhaseLift` lists only `propext`,
`Classical.choice` and `Quot.sound`.
