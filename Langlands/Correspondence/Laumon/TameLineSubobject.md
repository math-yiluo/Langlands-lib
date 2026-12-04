# A tame lisse line after extending the constants

`tameLisseLineAfterConstantExtension` proves
`TameLisseLineAfterConstantExtensionStatement`, the first step of the
filtration used in Laumon (1987), (2.5.1)–(2.5.3), pp. 165–167. Every
tame lisse sheaf of positive rank on the punctured end trait admits,
after a finite extension of the constants, a tame lisse subobject of
rank one whose quotient is again tame and lisse. Laumon passes to an
algebraically closed field of constants, where a simple tame inertia
module has rank one ((2.1.4), p. 154). The Lean proof stays over finite
fields: it constructs a line stable under every Galois element of the
end field whose restriction to the constants belongs to an open
subgroup `H` of the Galois group of the constants, and it chooses a
finite extension `E` of the constants whose fixing subgroup is
contained in `H`.

## General lemmas

- `apply_eq_self_of_finiteField`: if `e : Ω₁ →+* Ω₂` intertwines `τ` with
  `σ` and `σ` fixes the image of a finite field `k₀`, then `τ` fixes the
  image of `k₀` under any ring homomorphism into `Ω₁`. The image under
  `e` consists of solutions of \(x^{|k_0|}=x\), and all of them lie in
  the image of `k₀`.
- `exists_stable_line_of_linearEquiv`: a linear equivalence intertwining
  `ρ ∘ φ` with `ρ'` carries a line stable under every `ρ (φ h)` to a line
  stable under every `ρ' h`.
- `commute_of_map_commutator_eq_one`: a monoid homomorphism that kills
  \(ghg^{-1}h^{-1}\) sends `g` and `h` to commuting elements.
- `exists_lisse_line_shortExact`: for a lisse monodromy that is an
  equivalence at a geometric point of a locally Noetherian scheme, a
  monodromy-stable line in the stalk of a lisse sheaf `B` is the image of
  a lisse sheaf `A` (by `exists_hom_range_eq`). The map is a monomorphism
  since it is injective on the stalk, and its cokernel `C` is lisse by
  `IsAdicLisseSheaf.kernel_cokernel`. Naturality, injectivity on the stalk
  of `A` and surjectivity on the stalk of `C` show that an element acting
  trivially on the stalk of `B` acts trivially on the stalks of `A` and
  `C`. `exists_lisse_line_shortExact_field` specializes this to the
  monodromy of a field through `fieldMonodromy_isEquivalenceAt`.

## The end trait

`commutator_mem_endWildInertia` shows that the commutator of two inertia
elements of the henselian end field is wild. By
`henselianCompletionRamification` both are restrictions of inertia
elements of the Laurent series field, whose commutator is wild by
`commutator_mem_localWildInertia`, and
`mem_endWildInertia_completionRestriction` carries it back to the end.
The kernel of the restriction `constantsGalois` to the constants is the
inertia group (`constantsGalois_eq_one_iff`). For a tame sheaf the
commutator acts trivially, so `commute_fieldMonodromy_of_tame` shows
that inertia acts by commuting operators.

`exists_dense_zpowers_constantsGalois` lifts a topological generator of
the Galois group of the constants (`exists_dense_zpowers_of_isSepClosure`,
`constantsGalois_surjective`). With the continuity of the matrix
coefficients (`continuous_fieldMonodromy_coeff`) and of
`constantsGalois`, `exists_stable_line_of_procyclic_quotient` then gives
`exists_end_stable_line`: a line in the stalk stable under all Galois
elements whose restriction to the constants lies in an open subgroup
`H`.

## Extending the constants

The Krull topology gives a finite subextension `E` of the constants whose
fixing subgroup lies in `H`. `endConstantExtensionRes_apply_eq_self`
applies `apply_eq_self_of_finiteField` to the embedding of the separable
closures (`endClosureMap_endConstantExtensionRes`): restriction from the
Galois group over `endField E` fixes every element of `E`. Hence
`constantsGalois_endConstantExtensionRes_mem_fixingSubgroup` places these
restrictions in the fixing subgroup of `E`, and the line is stable under
them.

`exists_line_constantExtension_of_stable` moves the line to the stalk of
`endLisseConstantExtension` through the intertwining equivalence
`endLisseConstantExtensionEquiv` and applies
`exists_lisse_line_shortExact_field`. The extended sheaf is tame by
`isTameEndLisse_constantExtension`, so wild inertia acts trivially on
the subobject and the quotient, and the subobject has rank one.
