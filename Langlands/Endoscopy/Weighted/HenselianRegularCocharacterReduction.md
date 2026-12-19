# The regular integral cocharacter from Steinberg's centralizer theorem

This module states, and does not prove, one proposition in the namespace
`Langlands.Endoscopy.Weighted`:

```
HenselianFixedCosetRegularCocharacterReductionStatement : Prop :=
  FixedTorusCentralizerStatement.{u} → HenselianFixedCosetRegularCocharacterStatement.{u}
```

Both sides are propositions stated in the modules named below.

- `FixedTorusCentralizerStatement` (module
  `Langlands.Endoscopy.Weighted.FixedTorusCentralizer`) is the field
  statement: over a field of characteristic zero, the centralizer of a
  maximal torus of the neutral fixed group of a finite-order automorphism of
  a connected reductive group is a maximal torus of the group (Kottwitz and
  Shelstad, *Foundations of twisted endoscopy*, Theorem 1.1.A(3),(4), due to
  Steinberg).
- `HenselianFixedCosetRegularCocharacterStatement` (module
  `Langlands.Endoscopy.Weighted.HenselianFixedCoset`) is the integral
  statement. Let $R$ be a strictly Henselian Noetherian valuation ring with
  fraction field $K$ of characteristic zero, $M$ a reductive model of $G$,
  $N$ a reductive model of the neutral fixed group $D$ of a finite-order
  automorphism, and `e : N.Hom M i` a closed model homomorphism. Then there
  are a cocharacter $\chi$ of $N$ and a closed split torus $t : T_R \to M$
  such that the centralizer in $G$ of the generic fibre of $e \circ \chi$ is
  represented by the generic fibre of $t$.

Both sides are taken at the same universe level `u`. The implication uses the
field statement only for the fraction field $K$ of $R$.

## Mathematical origin

The implication is the "Regular cocharacter" step of the decomposition
described in `HenselianFixedCoset.md`. The reductive model $N$ has a split
maximal torus $S$ over the strictly Henselian ring $R$, whose generic fibre is
a maximal torus of $D$. By the field statement, the centralizer of $S_K$ in
$G$ is a maximal torus $T$ of $G$. The centralizer $Z_M(S)$ is a reductive
closed subgroup of $M$ (B. Conrad, *Reductive group schemes*, source
`conrad-2014-reductive-group-schemes`, printed p. 83). It has a split maximal
torus $T_R$, whose generic fibre is a maximal torus of $Z_M(S)_K \cong T$,
hence all of it. A cocharacter of $S$ that pairs nontrivially with every
nonzero weight of $S_K$ on the Lie algebra of $G$ has the same centralizer as
$S_K$, which is $T$.
