# Infinity-to-zero local Fourier vanishing for slopes at least one

The module `Langlands.Correspondence.Laumon.LocalFourierInfinityZeroVanishingProof` proves
`LocalFourierInfinityZeroVanishingStatement` ([statement](LocalFourierSlopeVanishing.md)) as the
theorem `Langlands.Henniart.Laumon.localFourierInfinityZeroVanishing`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.5.4), printed p. 167, for the phases
\((\infty,0')\) and \((\infty',0)\). For a nontrivial character \(\psi\), the local Fourier
transform \(\mathcal F^{(\infty,0')}_\psi(V)\) is zero for every lisse input \(V\) at \(\infty\)
whose slope support lies in \([1,\infty)\), and \(\mathcal F^{(\infty',0)}_\psi(V)\) is zero for
every lisse input \(V\) at \(\infty'\) with the same bound. In the Lean statement this is
`IsZero` of the degree-one stalk that defines the local transform (Laumon's definition
(2.4.2.3), p. 163).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Proof

The theorem `localFourierInfinityZeroVanishing_of_inputs`
([module](LocalFourierInfinityZeroVanishingInputs.md)) proves
`LocalFourierInfinityZeroVanishingInputsStatement`: `FourierFiniteVanishingCyclesStatement` and
`FourierLocalRankStatement` together imply `LocalFourierInfinityZeroVanishingStatement`. The
proof applies it to the Library theorems proving these two statements, in the order of its
hypotheses.

| Statement | Source | Theorem | Proof module |
| --- | --- | --- | --- |
| `FourierFiniteVanishingCyclesStatement` | Laumon, Proposition (2.3.2.1) and (2.3.2), pp. 159–160 | `fourierFiniteVanishingCycles` | [FourierFiniteCyclesProof](FourierFiniteCyclesProof.md) |
| `FourierLocalRankStatement` | Laumon, Proposition (2.3.1.1), pp. 158–159 | `fourierLocalRank` | [FourierLocalRankProof](FourierLocalRankProof.md) |

The first is the comparison of the vanishing cycles of the Fourier transform at a finite target
point with those of the shifted extended kernel at infinity; the second gives Laumon's
conductor formulas for the ranks of the Fourier transform. Inside
`localFourierInfinityZeroVanishing_of_inputs`, they yield the rank formulas of Corollaire
(2.3.2.3), p. 160, at the finite target points (`fourierFiniteCycleRank_of_inputs`). The
reduction `localFourierInfinityZeroVanishingReduction`
([module](LocalFourierInfinityZeroVanishingReduction.md)) chooses, by the canonical extension
of Laumon (2.2.2.2) (`exists_lisse_upperStar_puncturedEndToGm`), a lisse sheaf \(F\) on
\(\mathbb G_m\) (`gmOpen k`) whose pullback along `puncturedEndToGm` to the punctured end at
infinity is isomorphic to \(V\); because the slope support at infinity lies in \([1,\infty)\),
disjoint from \([0,1)\), Corollaire (2.3.2.3)(ii) gives the vanishing of the degree \(-1\) stalk
of \(j_!F[1]\) at the finite origin chart, and the stalk comparison of Lemme (2.4.2.1)(ii),
p. 162 (`localFourierInfinityZeroStalkComparison`), transports this vanishing to the
degree-one stalk that defines the local transform.

The proof is the single application

```lean
localFourierInfinityZeroVanishing_of_inputs fourierFiniteVanishingCycles fourierLocalRank
```

The theorem is in the namespace `Langlands.Henniart.Laumon`, and the module imports
`LocalFourierInfinityZeroVanishingInputs`, `FourierFiniteCyclesProof` and
`FourierLocalRankProof`. `#print axioms localFourierInfinityZeroVanishing` lists only
`propext`, `Classical.choice` and `Quot.sound`.
