# The finite coefficient model of a lisse `ℓ`-adic sheaf on a curve

The module `Langlands.Correspondence.Laumon.LisseTorsionModel`, namespace
`Langlands.Henniart.Laumon`, proves `LisseTorsionModelStatement` (module
`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`) by the theorem `lisseTorsionModel`.

The statement: let `X` be a smooth integral curve over a finite field `k`, `ℓ ≠ char k` a prime
and `U ⊆ X` a nonempty open.

1. For every lisse `ℓ`-adic sheaf `F` on `U` there are a finite field `Λ` of characteristic `ℓ`
   and a finite locally constant étale sheaf `F₀` of `Λ`-modules on `U` with
   `torsionGenericRank Λ U F₀ = lisseRank ℓ U F`, the same compact-support Euler characteristic
   `χ_c(U_k̄, F₀) = χ_c(U_k̄, F)` (`torsionCompactEulerCharacteristic` on the left,
   `compactEulerCharacteristic` of `lisseComplex ℓ U F` on the right), and, at every completion
   choice `c` at a point `z` of `X`, the same Swan conductor
   `torsionCompletionSwan Λ F₀ c.datum = completionSwan U ℓ F c.datum`.
2. For every finite field `Λ` of characteristic `ℓ`, the constant sheaf `Λ_U` and the monoidal
   unit `ℚ̄_ℓ` of `Dᵇc(U)⟦ℚ̄_ℓ⟧` have the same compact-support Euler characteristic.

The statement is the comparison of coefficients that the Library uses to pass from the finite
coefficient Euler–Poincaré formula of Raynaud (1965, §3, Théorème 1, p. 133) to the `ℓ`-adic
formula of Laumon (1987, Théorème (2.2.1.2), p. 156); it is not a numbered statement of either
source. Raynaud reduces modulo `ℓ` only in a special case. By §4, remark (a), p. 135, two
`ℤ_ℓ`-free `G`-modules with the same character (isomorphic over `ℚ_ℓ`) have reductions with the
same class in the Grothendieck group of finite `𝔽_ℓ[G]`-modules. On pp. 135–136 he uses this to
deduce his formula (3) for constant `𝔽_ℓ` coefficients on a projective Galois cover `C′ → C` of
group `G` from the character identity (4) of `ℤ_ℓ`-free `G`-modules, which relates the `ℓ`-adic
cohomology of `C′` to representation modules of `G`. The comparison on `U` proved here comes
instead from the Library's results on lattice reductions, described below. The page
`AdicEulerPoincareInputs.md` explains the definitions and the role of the statement; this page
describes the Lean proof.

## Proof

`lisseTorsionModelReduction` (module `Langlands.Correspondence.Laumon.LisseTorsionModelReduction`)
proves that four statements about lattice reductions, stated in
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`, imply `LisseTorsionModelStatement`.
The theorem `lisseTorsionModel` applies it to proofs of the four statements:

| Input | Proof | Module |
| --- | --- | --- |
| `LisseLatticeReductionStatement`: existence of a finite locally constant lattice reduction of every lisse sheaf, and `Λ_U` is one of the constant sheaf `ℚ̄_ℓ` | `lisseLatticeReduction` | `Langlands.Correspondence.Laumon.LisseLatticeReductionProof` |
| `LatticeReductionRankStatement`: a lattice reduction has the rank of the sheaf | `latticeReductionRank` | `Langlands.Correspondence.Laumon.LatticeReductionRank` |
| `LatticeReductionSwanStatement`: a lattice reduction has the Swan conductors of the sheaf | `latticeReductionSwan` | `Langlands.Correspondence.Laumon.LatticeReductionSwanProof` |
| `LatticeReductionEulerCharacteristicStatement`: a finite locally constant lattice reduction has the compact-support Euler characteristic of the sheaf | `latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso latticeReductionModelStatement` | see below |

The Euler characteristic input is itself a composite.
`latticeReductionEulerCharacteristicReduction` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction`) proves that
`FiniteLocallyConstantGenericIsoStatement` and `LatticeReductionModelStatement` imply
`LatticeReductionEulerCharacteristicStatement`. The first is proved by
`finiteLocallyConstantGenericIso` (module
`Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof`): on a nonempty open `U`
with integrally closed local rings of an integral locally noetherian scheme, two finite locally
constant étale sheaves of `Λ`-modules whose generic Galois modules
`torsionGenericMonodromy Λ U Gᵢ` are isomorphic are isomorphic sheaves. The
second is proved by `latticeReductionModelStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionModelProof`): the reduction of a stable lattice
along any ring homomorphism to a finite field has a finite locally constant model with the
compact-support Euler characteristic of the sheaf.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The page `AdicEulerPoincareInputs.md` gives the files and checksums of both sources.

- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`. Cited:
  §3, Théorème 1, p. 133; §4, remark (a) on the reductions modulo `ℓ` of `ℤ_ℓ`-free `G`-modules
  with the same character, p. 135, and the deduction of formula (3) for constant `𝔽_ℓ`
  coefficients on a projective Galois cover from the character identity (4) by reduction modulo
  `ℓ`, pp. 135–136.
- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
  conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`. Cited:
  Théorème (2.2.1.2), p. 156.
