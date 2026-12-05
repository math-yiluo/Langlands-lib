# The Harris–Clozel statements as cases of the simple global correspondence (statement)

This module states two propositions and contains no proof.

## `HarrisClozelSupercuspidalMultiplicityOneStatement`

Multiplicity one for the Harris division datum. The binders are those of
`HarrisClozelSupercuspidalGlobalJLStatement` (module of the same name): a totally real field
`E₀`, a CM field `E` quadratic over it with compact adele quotient, a central simple unitary datum
`D` of degree `r + 1` on the algebra `A`, a cuspidal realization `S` of `GL_{r+1}` over `E` with a
spectral presentation `P`, a finite place `v` of `E` with conjugate `w`, and the statements
`hCST`, `hG`. The hypotheses are those of the Harris statement that the conclusion uses: `v ≠ w`,
`A` a division algebra (`D.IsDivision`), division at `v` and at `w`, split at every other finite
place, and the component of `P` at `v` supercuspidal.

Conclusion: let `T` be a closed irreducible summand of the canonical quotient `L²` of the unit
group of `A` having a finite constituent `τ` at `v` that is a division local transfer
(`IsDivisionLocalTransfer`) of the component of `P` at `v`. Then every closed irreducible
summand `T'` with an isometric equivariant equivalence `T ≃ T'` is equal to `T`.

The summand `T` produced by `HarrisClozelSupercuspidalGlobalJLStatement` has such a constituent:
its clause at `v` provides it. This is the multiplicity one of Clozel's Théorème 3.3 (ii) in the
form used for a twisted coefficient: the trace of an involution on the multiplicity space of `T`.

## `HarrisClozelSupercuspidalCorollariesStatement`

```
HarrisClozelSupercuspidalCorollariesStatement : Prop :=
  DivisionAlgebraSupercuspidalGlobalTransferStatement →
    DivisionAlgebraSupercuspidalMultiplicityOneStatement →
      HarrisClozelSupercuspidalGlobalJLStatement ∧ HarrisClozelSupercuspidalMultiplicityOneStatement
```

The transfer from `GL_{r+1}` and multiplicity one, stated for every number field and every
central division algebra with two division places (`IsTwoPlaceDivisionDatum`), imply the two
statements for the Harris datum.

## Why the implication holds

1. The Harris datum is a two-place datum: `A` is a central division algebra of dimension
   `(r + 1)²` over `E`, division at `v ≠ w`, split at every other finite place; the infinite
   places of the CM field `E` are complex, so `E_∞ ⊗ A` is a matrix algebra over the infinite
   adele ring.
2. The source conditions of the Harris statement contain those of
   `IsSupercuspidalTransferSource` (trivial on the split centre, irreducible admissible
   components, supercuspidal at `v`, square-integrable at `w`), and the conclusion of
   `DivisionAlgebraSupercuspidalGlobalTransferStatement` is the conclusion of the Harris
   statement.
3. A summand with a finite constituent at `v` that is a division local transfer of a
   supercuspidal component is in the class `IsSupercuspidalDivisionSummand`, so
   `DivisionAlgebraSupercuspidalMultiplicityOneStatement` applies.

## Relation with `DivisionAllPlacesUniquenessStatement`

`DivisionAllPlacesUniquenessStatement` (proved in the Library, for totally complex fields) gives
an isometric equivalence between two closed irreducible summands with common constituents at
every finite place and a common archimedean constituent, for every such pair. For summands of the
supercuspidal class, `DivisionAlgebraSupercuspidalRigidityStatement` gives more, equality, from
common constituents at almost all finite places; with
`DivisionAlgebraSupercuspidalMultiplicityOneStatement`, `DivisionAllPlacesUniquenessStatement`
gives equality only for agreement at every place. Neither statement implies the other in full:
the uniqueness statement covers all summands, the rigidity statement only the class.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991) (`clozel-1991-selfdual-galois`): Théorème 3.3 (i) and
  (ii), printed p. 108 (PDF p. 13).

This is derived content: the propositions specialize the general statements to the Harris
datum.

## Boundary

This module states the propositions and does not prove them.
