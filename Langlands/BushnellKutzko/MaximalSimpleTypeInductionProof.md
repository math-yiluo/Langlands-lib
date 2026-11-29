# Compact induction from a maximal simple type: assembly

Module: `Langlands.BushnellKutzko.MaximalSimpleTypeInductionProof`, namespace
`Langlands.BushnellKutzko` (most results in `Langlands.BushnellKutzko.GLSimpleTypeData`).

The module assembles Bushnell–Kutzko's induction theorem (C. J. Bushnell and P. C. Kutzko,
*The admissible dual of GL(N) via compact open subgroups* (1993), (6.1.2) and (6.2.2)). It uses
a support criterion for compact induction from an abstract type `(J, ρ)`, proved in the modules
`Langlands.Representation.Induction.CarayolSupport`, `CarayolIrreducible` and
`CarayolExhaustion` (namespace `Langlands.Induction.Carayol`). Bushnell and Kutzko derive
irreducibility and supercuspidality from H. Carayol, *Représentations cuspidales du groupe
linéaire*, Ann. Sci. ÉNS (4) 17 (1984), Proposition 1.5, which tests restrictions of the
inducing representation `Λ` of `Eˣ J`. They derive uniqueness from their (6.1.2). The Library
derives irreducibility and uniqueness from the support criterion instead, and
supercuspidality from compactly supported coefficients. The page of `CarayolSupport` compares
the two routes. The module also uses the properties of
the pair `(Eˣ J, ρ)` from `Langlands.BushnellKutzko.MaximalTypeExtension`, the coefficient
support computation of `Langlands.Representation.Induction.CompactInductionCoefficients`, and
Harish-Chandra's criterion in the form
`Langlands.GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients` (module
`Langlands.Representation.Induction.CompactInductionSupercuspidal`). The statement is
`Langlands.BushnellKutzko.MaximalSimpleTypeInductionStatement`. Throughout, `d` is an exhibited
simple type `(J, ρ)` in `GL_n(F)`, `H = d.extensionSubgroup` is the group `Eˣ J`, and
`d.compactInduce Λ` is the Library's compact induction from `H`, applied to the universe lift
of `Λ`.

## Contents

* `exists_smoothRep_equiv_of_finiteDimensional`: a finite-dimensional smooth complex
  representation is equivalent to a bundled smooth representation on a carrier in any
  prescribed universe. The carrier is `ULift (Fin m → ℂ)` with `m` the dimension; the action is
  transported by `Langlands.transportRepresentation`.
* `GLSimpleTypeData.isAdmissible_of_isIrreducible`: irreducible smooth representations of
  `GL_n(F)` are admissible. This is the first part of the Library's
  `Langlands.AllField.CuspidalSupport.cuspidalEmbedding` for the local field data
  `LocalFieldData.ofInstances F`.
* `GLSimpleTypeData.compactInduce_representation`: the action of `d.compactInduce Λ` is
  `compactInduced H` of the universe lift of `Λ`, by definition.
* `GLSimpleTypeData.inducing_universeLift`: if `Λ` is an inducing representation
  (`d.IsInducingRepresentation Λ`: irreducible and containing `ρ` on restriction to `J`), its
  universe lift is smooth and irreducible and has a nonzero `J`-map from `ρ`.
* `GLSimpleTypeData.exists_inducing_of_subrepresentation`: let `X` be a finite-dimensional
  `H`-subrepresentation of `π|_H` that is smooth and irreducible and contains `ρ`. Then `X` is
  realized as an inducing representation `Λ` in any universe. The universe lift of `Λ` keeps
  these properties and a nonzero `H`-map into `π|_H`.
* `GLSimpleTypeData.exists_inducing_of_containsType`: an irreducible smooth representation `π`
  of `GL_n(F)` containing `ρ` gives such a `Λ`. Here `π` is admissible by
  `isAdmissible_of_isIrreducible`, and `X` comes from `exists_inducing_subrepresentation`.

## Main results

`GLSimpleTypeData.maximalSimpleTypeInduction_of` proves the four conclusions of
`MaximalSimpleTypeInductionStatement` for `d`. Its hypotheses are:

* `ρ` is finite-dimensional and nonzero;
* `hnorm`: `H` normalizes `(J, ρ)`. Every `h ∈ H` normalizes `J`, and some linear automorphism
  of `ρ` intertwines `ρ` with `j ↦ ρ(h j h⁻¹)`;
* `hint`: every element of `GL_n(F)` intertwining `ρ` with itself lies in `H`;
* `hsc`: if `Λ` is an inducing representation and `d.compactInduce Λ` is irreducible, then
  `d.compactInduce Λ` is supercuspidal.

The theorem does not assume `d.period = 1`.

Proof, clause by clause.

1. Existence. `exists_irreducible_containing` gives an irreducible smooth `C` of `GL_n(F)`
   containing `ρ`; then apply `exists_inducing_of_containsType` to `C`.
2. Irreducibility and supercuspidality. The universe lift of `Λ` satisfies the hypotheses of
   `isIrreducible_compactInduced`. Surjectivity of the type sum comes from
   `typeSum_surjective`, which uses `hnorm`. Supercuspidality is `hsc`.
3. Exhaustion. For `π` irreducible and containing `ρ`, `exists_inducing_of_containsType` gives
   `Λ` together with a nonzero `H`-map from its universe lift into `π|_H`. The Frobenius step
   `nonempty_compactInduced_equiv_of_inducing` gives `d.compactInduce Λ ≅ π`.
4. Uniqueness. `nonempty_equiv_of_compactInduced_equiv`, applied to the universe lifts of `Λ`
   and `Λ'`, gives an equivalence of the lifts. Composing with the equivalences
   `universeLiftEquiv` gives `Λ ≅ Λ'`.

## Supercuspidality and the final theorem

`GLSimpleTypeData.isSupercuspidal_compactInduce`: let `d.period = 1` and `n > 0`. If
`d.compactInduce Λ` is irreducible, it is supercuspidal. The proof has three steps.

1. `d.compactInduce Λ` is admissible by `isAdmissible_of_isIrreducible`.
2. `H` is open (`isOpen_extensionSubgroup`), and `H ∩ {g : |det g| = 1}` is compact
   (`isCompact_extensionSubgroup_inter_determinantNorm`, which needs period one). So
   `Langlands.Induction.hasCompactSupport_determinantUnit_coefficient` shows that every
   coefficient `g ↦ ℓ (π g v)`, with `ℓ` smooth in the dual, has compact support on the kernel
   of `|det|`.
3. `Langlands.GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients` turns
   admissibility and these compact coefficients into supercuspidality.

`maximalSimpleTypeInduction` proves `MaximalSimpleTypeInductionStatement`. Given `d` with
`d.period = 1`, it applies `maximalSimpleTypeInduction_of`. The instances and the hypotheses
`hnorm` and `hint` come from the module `Langlands.BushnellKutzko.MaximalTypeExtension`:

* `finiteDimensional` and `nontrivial` give the two instances;
* `exists_linearEquiv_conj` gives `hnorm`;
* `mem_extensionSubgroup_of_intertwines` gives `hint`.

The hypothesis `hsc` is `isSupercuspidal_compactInduce`, proved in this module (above). That
proof combines the coefficient bound of
`Langlands.Representation.Induction.CompactInductionCoefficients`, Harish-Chandra's criterion
from `Langlands.Representation.Induction.CompactInductionSupercuspidal`, and the compactness of
`Eˣ J ∩ {g : |det g| = 1}` from `MaximalTypeExtension`.
