# A norm-kernel Hecke character with a prescribed component at a place (statement)

Module `Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceStatement`, namespace
`Langlands.Global.HeckeCharacter`. It contains one proposition definition and no proof:

- `Langlands.Global.HeckeCharacter.CyclicNormKernelCharacterAtPlaceStatement.{uF, uE}`.

## Statement

Let `E/F` be a cyclic Galois extension of number fields (`F : Type uF`, `E : Type uE`,
`[Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]`) and `v` a finite place of `F` such that
exactly one finite place of `E` lies above `v` (any two elements of `FinitePlacesAbove E v`
are equal). Write `F_v = v.adicCompletion F` and `E_v = F_v ⊗_F E`, an `F_v`-algebra of
dimension `[E : F]`, and `N : E_vˣ → F_vˣ` for the unit map of the algebra norm
`Algebra.norm F_v`.

Let `κ : F_vˣ →* ℂˣ` be a homomorphism whose kernel is exactly the image of `N`. Then there is
a Hecke character `η : HeckeCharacter F` (a continuous homomorphism from the idele class group
of `F` to `ℂˣ`) such that

- `η.HasNormKernel E`: `η` is trivial exactly on the image of the idele-class norm from `E`
  (module `Langlands.Global.HeckeCharacterNormKernel`), and
- `η.finiteComponent v x = κ x` for every `x ∈ F_vˣ`: the component of `η` at `v`, its
  composite with the inclusion of `F_vˣ` into the idele classes, is `κ`.

No continuity of `κ` is assumed. Its kernel, the local norm group, is open of finite index.

## Source and mathematical content

Henniart–Herb 1995, §8.2 (printed p. 173): "We are given a local character `κ_{v₀}` of
`F_{v₀}^×` defining `E_{v₀}`, and we choose a global idele class character `κ` of `F`, defining
`E`, whose component at `v₀` is `κ_{v₀}`." A character "defines" the cyclic extension when its
kernel is the norm group. The proposition is this choice, for a place `v₀` with a single place
of `E` above it, as in §8.2, where `E_{v₀}` is a field.

It is a consequence of class field theory. By the global reciprocity law the global norm residue
symbol is a surjection from the idele class group `C_F` onto `Gal(E/F)` with kernel `N C_E`
(Neukirch 1999, Chapter VI, Theorem 5.5, printed p. 391). By local-global compatibility
(Neukirch, Chapter VI, Proposition 5.6, printed p. 391) its restriction to `F_vˣ` is the local
norm residue symbol of `E_w/F_v`. By local class field theory (Neukirch, Chapter V, Theorem 1.3, printed pp. 320–321)
that symbol is a surjection onto the decomposition group with kernel the local norm group. With
one place above `v` the decomposition group is all of `Gal(E/F)`. So `F_vˣ` maps onto
`C_F / N C_E` with kernel the local norm group, and `κ` is the restriction of a unique character
of `C_F / N C_E`, which is `η`.

Sources: G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §8.2, printed p. 173; J. Neukirch, *Algebraic Number
Theory*, Grundlehren 322, Springer, 1999, Chapter V, §1 and Chapter VI, §5.
