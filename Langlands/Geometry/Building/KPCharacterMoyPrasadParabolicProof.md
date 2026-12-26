# Parabolic factorization and small normal subgroups for the character-defined filtration

The module `Langlands.Geometry.Building.KPCharacterMoyPrasadParabolicProof` proves
`CharacterMoyPrasadParabolicStatement` (module `KPCharacterMoyPrasadParabolic`). That
statement is Moy–Prasad 1996, Theorem 4.2, for the character-defined weak and strict
groups on the reduced building, together with the compact-open normal basis of deeper
groups. The module has three theorems: the proof, the reduction it applies, and a
corollary for the strict groups.

## `characterMoyPrasadParabolic`

```
theorem characterMoyPrasadParabolic : CharacterMoyPrasadParabolicStatement.{u}
```

This is `characterMoyPrasadParabolic_of_statements` (below) applied to two proofs:
`moyPrasadParabolicDecomposition` of `MoyPrasadParabolicDecompositionStatement`
(module `KPMoyPrasadParabolicProof`) and `moyPrasadDeeperNormalBasis` of
`MoyPrasadDeeperNormalBasisStatement` (module `KPMoyPrasadDeeperNormalBasisProof`).

## `characterMoyPrasadParabolic_of_statements`

```
theorem characterMoyPrasadParabolic_of_statements
    (hdec : MoyPrasadParabolicDecompositionStatement.{u})
    (hbasis : MoyPrasadDeeperNormalBasisStatement.{u}) :
    CharacterMoyPrasadParabolicStatement.{u}
```

It derives `CharacterMoyPrasadParabolicStatement` from two statements, taken as
hypotheses:

- `MoyPrasadParabolicDecompositionStatement` (module `KPMoyPrasadParabolic`) is the
  parabolic factorization of Moy–Prasad 1996, Theorem 4.2. It holds for every
  supplied centralizer filtration that satisfies the filtration axioms, with the
  translated groups `g G_{x,r} g⁻¹` and `g G_{x,r+} g⁻¹`.
- `MoyPrasadDeeperNormalBasisStatement` (module `KPMoyPrasadDeeperNormalBasis`)
  says that the translated deeper groups `g G_{x,s} g⁻¹` with `s > r` form a
  compact-open basis at the identity. It also says they are normal in
  `g G_{x,0} g⁻¹` and in `g G_{x,r} g⁻¹`. It holds for every open,
  double-root-commutator-friendly filtration that satisfies the axioms.

### Proof

Fix the data `F`, `G`, `P`, `hP`, and let `Zf` be the character centralizer
filtration `P.characterCentralizerFiltration hP`.

1. **The character-defined groups are translated filtration groups.** Let `x` be a
   point of the apartment, `g` a rational point and `r` a depth. Moy–Prasad §3.2
   gives `G_{g·x,r} = g G_{x,r} g⁻¹`. In the Library this is
   `characterMoyPrasad_smul`. The group at an apartment point is `Zf.moyPrasad x r`,
   by `characterMoyPrasad_apartmentMap`. Together these give
   `P.characterMoyPrasad hP (g • P.apartmentMap x) r =
   (Zf.moyPrasad x r).map (MulAut.conj g).toMonoidHom`. The same argument with
   `characterMoyPrasadPlus_smul` and `characterMoyPrasadPlus_apartmentMap` gives the
   corresponding identity for the strict groups and `Zf.moyPrasadPlus`. The proof
   records both identities as equalities of the functions `K` and `Kplus` of the
   statement.
2. **Factorization.** After rewriting `K` and `Kplus` by these equalities, the
   first conjunct is exactly `hdec` applied to `F`, `G`, `P`, `Zf`, `hP`, with the
   filtration axioms `characterCentralizerFiltration_axioms`.
3. **Deeper normal basis.** Fix `x`, `g`, `r`. Apply `hbasis` to `Zf`. Its
   hypotheses are `characterCentralizerFiltration_axioms`,
   `characterCentralizerFiltration_doubleRoot` and
   `characterCentralizerFiltration_isOpen`. After rewriting `K`, the depth-zero
   group is `(Zf.moyPrasad x 0).map (MulAut.conj g).toMonoidHom`.
   `CentralizerFiltration.moyPrasad_zero` identifies `Zf.moyPrasad x 0` with the
   parahoric `P.parahoricAt x`, which is the group that `hbasis` uses. After this
   rewriting, the second conjunct is exactly what `hbasis` gives.

## `characterMoyPrasadPlus_normalBasis`

```
theorem characterMoyPrasadPlus_normalBasis (P : ParahoricBuildingData G)
    (hP : P.SatisfiesApartmentAxioms) (y : P.ReducedBuilding) (r : ℝ≥0) :
    CompactOpenNormalBasis (P.characterMoyPrasadPlus hP y r)
      (Set.range fun s : Set.Ioi r => P.characterMoyPrasad hP y s)
```

(in the rational-point topology). Moy–Prasad §3.2 notes that the strict group `G_{y,r+}`
is the union of the groups `G_{y,s}` with `s > r`. The same deeper groups that form a
basis in `G_{y,0}` and `G_{y,r}` therefore also form a compact-open basis of normal
subgroups of `G_{y,r+}`, at every point `y` of the reduced building. The theorem is
`characterMoyPrasadPlus_normalBasis_of_parabolic` (module
`KPCharacterMoyPrasadParabolicTransport`) applied to `characterMoyPrasadParabolic`.
That module writes `y` as a translate `g · x` of an apartment point. It then passes from
the basis relative to `G_{y,r}` to the subgroup `G_{y,r+}`. This subgroup lies in
`G_{y,r}` by antitonicity, and it contains each `G_{y,s}` with `s > r`.
