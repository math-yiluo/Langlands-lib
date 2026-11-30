# Finite-kernel surjective homomorphisms over fields are isogenies

Lean module: `Langlands.GroupScheme.FieldFiniteKernelHomIsogeny`, namespace
`Langlands.GroupScheme.HomIsogeny`.

The module `Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny` proves, over an
algebraically closed field, that a surjective homomorphism `f : G ⟶ H` with finite kernel
is an isogeny (`isIsogeny_of_finite_kernel_of_surjective`). Here `G` is a proper group and
`H` a smooth, geometrically connected, separated group. This module removes the hypothesis
that the field is algebraically closed.

## Main result

`isIsogeny_of_finite_kernel_of_surjective_of_field`: let `K` be any field and
`f : G ⟶ H` a homomorphism of group objects in schemes over `Spec K` such that

- `G.X.hom` is proper;
- `H.X.hom` is smooth, geometrically connected and separated;
- the scheme kernel `(kernel f).X.hom` is finite;
- the underlying morphism `f.hom.hom.left` is surjective.

Then `IsIsogeny f`: the underlying morphism is finite, flat and surjective.

## Proof

- Finiteness: `isFinite_of_finite_kernel f` shows that `f.hom.hom.left` is finite. It is
  in the algebraically closed module but holds over any base scheme.
- Base change: let `Ω` be the algebraic closure of `K` and `b : Spec Ω ⟶ Spec K` the
  induced morphism. The base change `fΩ` of `f` along `b` fits into a pullback square
  with `f.hom.hom.left` (`pullback_over_map_isPullback`). So `fΩ` is again surjective, and
  `G_Ω` is proper and `H_Ω` smooth, geometrically connected and separated. Its kernel is
  finite by `finite_kernel_baseChange`. Then `isIsogeny_of_finite_kernel_of_surjective`
  over `Ω` shows that `fΩ` is flat.
- Descent of flatness: `b` is surjective, flat and quasi-compact. Flatness descends
  along such morphisms (`flat_descendsAlong_fpqc`). That instance is obtained from
  Mathlib's `HasRingHomProperty.descendsAlong_flat` and the algebraic fact
  `flat_codescendsAlong_faithfullyFlat`: if `T ⊗_R S` is flat over `T` and `T` is
  faithfully flat over `R`, then `S` is flat over `R` (`Module.Flat.of_flat_tensorProduct`).
  Applied to the pullback square, it shows that `f.hom.hom.left` is flat.

## Provenance

The claim is the implication (a) ⇒ (d) of Proposition 8.1 of J. S. Milne, *Abelian
Varieties* (1986, author revision of January 2, 2022, registered as
`milne-abelian-varieties-1986-author-2022`), PDF p. 12: a surjective homomorphism of
abelian varieties with finite kernel is finite, flat and surjective. Milne's proof also
starts with "we may suppose that `k` is algebraically closed". This module carries out
that reduction: flatness is checked after the faithfully flat base change to an algebraic
closure. Surjectivity is a hypothesis here and is not derived from dimensions.
