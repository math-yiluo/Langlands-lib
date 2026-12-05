# A norm-kernel Hecke character with a prescribed component at a place (proof)

Module `Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceProof`, namespace
`Langlands.Global.HeckeCharacter`. It contains two theorems:

- `cyclicNormKernelCharacterAtPlace : CyclicNormKernelCharacterAtPlaceStatement.{uF, uE}`, the
  proposition of the module `Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceStatement`,
  for independent universes `uF` and `uE`;
- `exists_coprime_pow_eq_of_ker_eq`, a lemma on complex characters used in the proof.

## Statement proved

Let `E/F` be a cyclic Galois extension of number fields and `v` a finite place of `F` such that
any two finite places of `E` above `v` are equal. Write `F_v = v.adicCompletion F` and
`N : (F_v ⊗_F E)ˣ → F_vˣ` for the unit map of `Algebra.norm F_v`. If `κ : F_vˣ →* ℂˣ` has
kernel exactly the image of `N`, there is a Hecke character `η` of `F` with `η.HasNormKernel E`
and `η.finiteComponent v x = κ x` for all `x ∈ F_vˣ`.

## The lemma on characters

`exists_coprime_pow_eq_of_ker_eq`: let `G` be a group, `n > 0`, and `ψ, κ : G →* ℂˣ` with the
same kernel and `ψ x ^ n = 1` for all `x`. Then there is a natural number `i` prime to `n` with
`κ x = ψ x ^ i` for all `x`.

Proof as implemented:

1. The range of `ψ` lies in the group of `n`-th roots of unity of `ℂ`, so it is a finite subgroup
   of `ℂˣ` and therefore cyclic (`isCyclic_subgroup_units`). Choose `g ∈ G` such that `ψ g`
   generates it (`IsCyclic.exists_generator`). Every value `ψ x` is then `(ψ g) ^ m` for some
   integer `m`.
2. Since `ψ` and `κ` have the same kernel, `(ψ g) ^ j = 1` exactly when `(κ g) ^ j = 1`, so the
   two values have the same order `k` (`orderOf_eq_orderOf_iff`). It divides `n` because
   `(ψ g) ^ n = 1`, so `k > 0`.
3. `ψ g` is a primitive `k`-th root of unity (`IsPrimitiveRoot.orderOf`) and `κ g` is a `k`-th
   root of unity, so `κ g = (ψ g) ^ i₀` for some `i₀`
   (`IsPrimitiveRoot.eq_pow_of_mem_rootsOfUnity`). As `κ g` has order `k`, it is also a primitive
   `k`-th root, so `i₀` is prime to `k` (`IsPrimitiveRoot.pow_iff_coprime`).
4. If `ψ x = (ψ g) ^ m`, then `x g⁻ᵐ` lies in the kernel of `ψ`, which is the kernel of `κ`, so
   `κ x = (κ g) ^ m = ((ψ g) ^ m) ^ i₀ = ψ x ^ i₀`. Also `ψ x ^ k = 1`, so the order of `ψ x`
   divides `k`.
5. The reduction map `(ℤ/nℤ)ˣ → (ℤ/kℤ)ˣ` is surjective (`ZMod.unitsMap_surjective`), so the unit
   `i₀ mod k` lifts to a unit `u` modulo `n`. Its representative `i = u.val` is prime to `n`
   (`ZMod.val_coe_unit_coprime`) and congruent to `i₀` modulo `k`. Since the order of `ψ x`
   divides `k`, `ψ x ^ i = ψ x ^ i₀ = κ x` (`pow_eq_pow_iff_modEq`).

## Proof of the theorem

1. **The place above `v`.** `w = placeAbove E v` is a finite place of `E` above `v`. By hypothesis
   every place above `v` equals `w`.
2. **Comparison of the two norm groups.** `BaseChange.uniquePlaceTensorEquiv w hw` (module
   `Langlands.Global.AdelicFunctoriality.UniquePlaceTensor`) is an isomorphism of
   `F_v`-algebras `F_v ⊗_F E ≃ E_w` at a place with a single place above it. An algebra
   isomorphism preserves the algebra norm (`Algebra.norm_eq_of_algEquiv`), and the local norm
   `FiniteExtension.localUnitNorm v w` is `Algebra.norm F_v` on the units of `E_w`. Applying the
   isomorphism and its inverse to units shows that the image of `N` equals the range of
   `localUnitNorm v w`.
3. **A fixed norm-kernel character.** `cyclicNormKernelCharacter` (module
   `Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof`) gives `η₀` with
   `η₀.HasNormKernel E` and `orderOf η₀ = [E : F]`. Hence `η₀ y ^ [E : F] = 1` for every idele
   class `y`.
4. **The local kernel.** By `finiteComponent_ker_eq_localNorm` (module
   `Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel`), the kernel of the component
   `ψ = η₀.finiteComponent v` is the range of `localUnitNorm v w`. By step 2 and the hypothesis on
   `κ`, this is the kernel of `κ`.
5. **The power.** The lemma, applied to `ψ`, `κ` and `n = [E : F] > 0`
   (`Module.finrank_pos`), gives `i` prime to `[E : F]` with `κ = ψ ^ i`. Put `η = η₀ ^ i`.
   - Its component at `v` sends `x ∈ F_vˣ` to
     `η₀ (finiteClassInclusion F v x) ^ i = ψ x ^ i = κ x` (`ContinuousMonoidHom.pow_apply`;
     `finiteComponent` is composition with `finiteClassInclusion`).
   - Its kernel is the norm image: `η₀ y` is a root of unity of order dividing `[E : F]`. Since
     `i` is prime to `[E : F]`, `η₀ y ^ i = 1` holds exactly when `η₀ y = 1`
     (`pow_eq_one_iff_of_coprime`), that is, exactly when `y` lies in the image of the
     idele-class norm.

## Relation to the sources

In Henniart–Herb 1995, §8.2, printed p. 173, `E/F` is a cyclic extension of global fields of
degree `d`, split at all infinite places in the number field case, with a place `v₀` of `F` such
that `E_{v₀} = E ⊗_F F_{v₀}` is a field. The paper then reads: "We are given a local character
`κ₀` of `F_{v₀}^×` defining `E_{v₀}`, and we choose a global idele class character `κ` of `F`,
defining `E`, whose component at `v₀` is `κ₀`." The theorem supplies this choice for a cyclic
extension of number fields at a finite place with a single place of `E` above it (then
`F_v ⊗_F E` is isomorphic to the field `E_w`, step 2). "Defining `E_{v₀}`" is read as having the
norm group of `F_v ⊗_F E` as kernel, and "defining `E`" as `HasNormKernel E`. The theorem imposes
no condition at the infinite places, so it covers the paper's case of an extension split at all
infinite places.

The statement's Markdown explains the choice by class field theory: the restriction of the global
norm residue symbol to `F_vˣ` is the local norm residue symbol, which is onto `Gal(E/F)` when one
place lies above `v` (Neukirch 1999, Chapter VI, Theorem 5.5 and Proposition 5.6, and Chapter V,
Theorem 1.3). The Lean proof constructs the prescribed component differently, by adjusting a fixed
global norm-kernel character by a power prime to `[E : F]`; it does not prove, as a separate step,
that the local symbol at `v` is onto the decomposition group. From global class field theory it
uses the existence of `η₀` and its order, through `cyclicNormKernelCharacter`. The local input is
the equality of the kernel of the component of `η₀` at `v` with the local norm group, supplied by
`finiteComponent_ker_eq_localNorm`. That equality rests on local class field theory: its proof,
through `cyclicFiniteLocalNormImage`, uses geometric local Weil reciprocity
(`canonicalStandaloneReciprocity`), whose construction uses the surjectivity of the finite local
Artin maps (module `Langlands.ClassFieldTheory.Local.FiniteArtinReconstruction`). The rest is the
group theory above: `κ` and the component of `η₀` are faithful characters of the same finite cyclic
quotient of `F_vˣ`, so one is a power of the other, with an exponent that can be chosen prime to
`[E : F]`.

Sources: G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §8.2, printed p. 173; J. Neukirch, *Algebraic Number
Theory*, Grundlehren 322, Springer, 1999, Chapter V, §1 and Chapter VI, §5.
