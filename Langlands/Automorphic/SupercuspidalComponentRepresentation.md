# Supercuspidal local components through their original action

Module `Langlands.Automorphic.SupercuspidalComponentRepresentation`, namespace
`Langlands.Automorphic.LocalRealization`.

`LocalRealization.IsSupercuspidal` (module `Langlands.Automorphic.SupercuspidalComponent`)
defines a local realization `A` of `GL_{r+1}` at a finite place `v` of a number field `K` to be
supercuspidal when it is irreducible and admissible and its canonical `p`-adic class
`A.padicClass hI hA` satisfies `Correspondence.IsSupercuspidalClass` for the `p`-adic field
`CompletionPadic.padicField v`.

## Result

`isSupercuspidal_iff_representation (A : LocalRealization K (r + 1) v)` states

```
A.IsSupercuspidal ↔ A.IsIrreducible ∧
  GeneralLinear.IsSupercuspidal (F := FiniteCompletion K v) (n := r + 1) A.representation
```

so supercuspidality of the class is irreducibility together with the Jacquet-vanishing condition
`GeneralLinear.IsSupercuspidal` (module `Langlands.Representation.Classification.Supercuspidal`)
for the original action of `GL_{r+1}(K_v)` on the space of `A`.

## Proof

A private lemma `padicClass_isSupercuspidal_iff` compares, for irreducible admissible `A`, the
class condition with the Jacquet-vanishing condition.

* The topology of `FiniteCompletion K v` equals the canonical topology of the `p`-adic field
  (`CompletionPadic.completion_topology_eq`), so the Jacquet-vanishing conditions over the two
  topologies agree.
* Forward: a supercuspidal class is the class of some supercuspidal representation `C`. Equality
  of automorphic classes (`Correspondence.automorphicClassOf_eq_iff`) gives an equivalence of
  `C` with the canonical object `A.padicObject hI hA`, and the Jacquet-vanishing condition
  passes along it (`GeneralLinear.isSupercuspidal_of_equiv`).
* Reverse: the canonical object itself, with irreducibility and the Jacquet-vanishing
  condition, is a supercuspidal representation whose class is the class of `A`.

`isSupercuspidal_iff_representation` unfolds `IsSupercuspidal` and applies the lemma; in the
reverse direction admissibility is the admissibility part of the Jacquet-vanishing condition.

The module is a basic comparison of two formulations of the same definition and follows no
external source.
