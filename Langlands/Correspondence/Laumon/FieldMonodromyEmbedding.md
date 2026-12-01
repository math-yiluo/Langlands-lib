# Trivial monodromy along an embedding of separable closures

Module `Langlands.Correspondence.Laumon.FieldMonodromyEmbedding`, namespace
`Langlands.Henniart.Laumon`.

`fieldMonodromy ℓ K Ω G` (module `FieldMonodromy`) is the monodromy representation of
`Gal(Ω/K)` on the stalk of a lisse sheaf `G` on `Spec K` at the geometric point given by a
separable closure `Ω` of `K`. This module proves one statement.

## Statement

`fieldMonodromy_eq_one_of_embedding`. Let `Y` be a scheme, `F` a lisse sheaf on `Y`,
`g : Spec K → Y`, and `L` a field extension of `K`. Let `Ω` and `ΩL` be separable closures of `K`
and `L`, with `ΩL` a `K`-algebra through `L`, and `ι : Ω → ΩL` a `K`-embedding. Let
`σ ∈ Gal(Ω/K)` and `τ ∈ Gal(ΩL/L)` with `ι (σ x) = τ (ι x)` for all `x ∈ Ω`. If `τ` acts as the
identity on the monodromy of the pullback of `F` along `Spec L → Spec K → Y`, then `σ` acts as
the identity on the monodromy of the pullback `g^*F`.

## Proof

Write `f : Spec L → Spec K` and `G = g^*F`. The pullbacks `(f ≫ g)^*F` and `f^*G` are isomorphic
(`adicUpperStarComp`); applying `fieldMonodromyFunctor` to this isomorphism gives an isomorphism
of representations of `Gal(ΩL/L)`, so `τ` also acts as the identity on the monodromy of `f^*G`.
The stalk comparison `fieldMonodromyBaseChange ι G` (module `FieldMonodromyBaseChange`) is a
linear isomorphism from the stalk of `G` at `Ω` to the stalk of `f^*G` at `ΩL`. By
`fieldMonodromyBaseChange_commutes` it carries the action of `σ` to the action of `τ`. Since the
action of `τ` is the identity and the comparison is injective, the action of `σ` is the identity.

## Axioms

`#print axioms Langlands.Henniart.Laumon.fieldMonodromy_eq_one_of_embedding` reports `propext`,
`Classical.choice` and `Quot.sound`.
