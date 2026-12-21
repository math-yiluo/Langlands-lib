# Generic summands across an isomorphism of groups

Module: `Langlands.Endoscopy.Tempered.FixesGenericTransport`, namespace
`Langlands.Endoscopy.Tempered`.

## Setting

`Tempered.Splitting R` (module `Tempered.GenericCoefficientStatement`) is a finite decomposition
of a representation `R` into admissible irreducible summands, given by inclusions and
projections. `Tempered.FixesGeneric T D U χ` says that each operator `T b` acts as the identity
on every summand of `D b` that has a nonzero `(U, χ)`-equivariant functional
(`Whittaker.functionals U χ`). This module transports these notions along a group
homomorphism `e : H →* G` that is surjective, or along an isomorphism of topological groups
`e : H ≃ₜ* G`.

## Declarations

- `comapCharacter e U χ : U.comap e →* ℂˣ`, the character `n ↦ χ (e n)` of the preimage of
  `U`. `comapCharacter_apply` unfolds it.
- `functionalsComapEquiv e he U χ ρ`: for a surjective homomorphism `e : H →* G` and a
  representation `ρ` of `G`,
  `functionals (U.comap e) (comapCharacter e U χ) (ρ.comp e) ≃ₗ[ℂ] functionals U χ ρ`. Both
  directions keep the underlying linear form (`functionalsComapEquiv_val`). A form that is
  equivariant on `U.comap e` is equivariant on `U` because every element of `U` is `e k` for
  some `k ∈ U.comap e`.
- `nontrivial_functionals_comap_iff` and `finrank_functionals_comap`: the two spaces are
  nontrivial together and have the same `finrank`.
- `Splitting.transfer e Φ D`: for `e : H ≃ₜ* G`, an equivalence
  `Φ : Representation.Equiv (R.comp e.toMonoidHom) R'` and a splitting `D` of the
  representation `R'` of `H`, a splitting of `R`. Its summands are `(D.rep a).comp e.symm`,
  which are admissible by `isAdmissible_comp_continuousMulEquiv` and irreducible by
  `isIrreducible_comp_continuousMulEquiv_iff`. The inclusions are `Φ.symm ∘ D.inc a` and the
  projections `D.proj a ∘ Φ` (`Splitting.transfer_inc`, `Splitting.transfer_proj`).
- `fixesGeneric_of_transfer e Φ T T' hT D U χ hfix`: let `Φ b` carry `T b` to `T' b`, that is
  `T' b (Φ b z) = Φ b (T b z)`. If `T` fixes every `(U, χ)`-generic summand of the transferred
  splittings `(D b).transfer e (Φ b)`, then `T'` fixes every
  `(U.comap e, comapCharacter e U χ)`-generic summand of `D`.

## Mathematical content

Composing with an isomorphism of groups changes neither the space of a representation nor its
irreducibility, admissibility or equivariant functionals, once the subgroup and the character
are moved along. In the proof of `fixesGeneric_of_transfer`, a summand `a` of `D b` that is
generic for `(U.comap e, χ ∘ e)` gives a summand `(D b).rep a ∘ e.symm` of the transferred
splitting. That summand is `(U, χ)`-generic by `nontrivial_functionals_comap_iff`, because
`((D b).rep a ∘ e.symm) ∘ e = (D b).rep a`. So `T b` fixes `Φ.symm ((D b).inc a z)`, and
applying `Φ` gives `T' b ((D b).inc a z) = (D b).inc a z`.

## Provenance

Derived. The module serves the passage, in AGIKMS *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv 2410.13504v3), Remark D.2.2, from the
orthogonal group `O_{2n}` to its identity component `SO_{2n}`. There the generic-action premise
of Appendix D.2 (the paired operator acts by one on the generic constituent) is used for
`SO_{2n}` realized in two ways, as a subgroup of `O_{2n}` and as a matrix model. The statements
are general and use no other result of the paper.
