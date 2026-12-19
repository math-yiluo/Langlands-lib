# Reduction: a stable torus through a fixed point from a stable maximal torus

The module `Langlands.GroupScheme.FiniteOrderStableTorusReduction` proves

```lean
theorem Langlands.GroupScheme.FiniteOrderStableTorusReduction.finiteOrderStableTorus_of_stableMaximalTorus
    (hstable : FiniteOrderStableMaximalTorusStatement.{u}) :
    FiniteOrderStableTorusStatement.{u}
```

`FiniteOrderStableMaximalTorusStatement` (in
[`FiniteOrderStableMaximalTorusStatement`](FiniteOrderStableMaximalTorusStatement.md)) says
that an automorphism of finite order of a smooth, affine, connected group scheme over an
algebraically closed field of characteristic zero maps some maximal torus into itself; it is
Steinberg's Theorem 7.5 for automorphisms of finite order. `FiniteOrderStableTorusStatement`
(in [`FiniteOrderStableTorusStatement`](FiniteOrderStableTorusStatement.md)) says that for a
connected reductive group `G` over such a field, an automorphism `α` of `G` of finite order
and an `α`-fixed `K`-point `s` lying in the image of a torus, some closed torus of `G` through
`s` is mapped into itself by `α`. The module proves no other statement of the Library and adds
no axioms.

## Declarations

In the namespace `Langlands.GroupScheme.FiniteOrderStableTorusReduction`:

- `cancel_of_mono`: a homomorphism `f` of group schemes whose underlying morphism
  `f.hom.hom` is a monomorphism can be cancelled on the right.
- `constantPoint_base`: the constant family `G.constantPoint g` of a base point `g`,
  evaluated on the base `Over.mk (𝟙 S)` itself, is `g`.
- `innerIso_hom_eq_id_of_comm`: the inner automorphisms of a commutative group scheme are
  the identity, because its points commute.
- `exists_stableTorus_of_central`: given the input statement, a closed subgroup
  `h : H ⟶ G` with `H` smooth, affine and connected, an automorphism `α` of `G` that restricts
  along `h` to an automorphism `αH` of `H` with `αH ^ m = 1` and `0 < m`, and a `K`-point `sH`
  of `H` whose inner automorphism is the identity and which lies in the image of a torus,
  there is a closed `α`-stable torus of `G`, contained in `H`, through `sH ≫ h`.
- `finiteOrderStableTorus_of_stableMaximalTorus`: the reduction stated above.

## Proof

Let `G`, `α`, `m`, `s` be as in the target statement, and let `s = t₀ ≫ i₀` with `i₀` a
homomorphism from a torus `T₀` to `G`.

1. **The centralizer.** `endomorphismFixedSubgroup_isClosedRepresentable` applied to the
   inner automorphism `Int(s) = (G.innerIso s).hom` gives a closed subgroup `c : C ⟶ G`
   representing its fixed subgroup functor, the centralizer of `s`. `C` is affine and of
   finite type because `c` is a closed immersion into the affine group `G`, and so smooth by
   `affineCartierSmooth` (characteristic zero). By
   `range_le_endomorphismFixedSubgroup_iff`, `c ≫ Int(s) = c`.
2. **Restriction of `α` to `C`.** `innerIso_hom_comp` gives
   `Int(s) ≫ f = f ≫ Int(s ≫ f)` for every homomorphism `f : G ⟶ G`, so `α` and `α⁻¹`,
   which fix `s`, commute with `Int(s)`. Hence `c ≫ α` and `c ≫ α⁻¹` land in the fixed
   subgroup and lift through `c` (`SubgroupFunctor.IsRepresentedBy.liftOfLE`) to
   endomorphisms `a`, `b` of `C`; cancelling the monomorphism `c` shows that they are
   inverse to each other.
3. **The identity component.** Let `H = identityComponent C` and
   `h = identityComponentι C ≫ c`, a closed subgroup of `G` whose underlying morphism is a
   monomorphism. `IdentityComponent.mapIso` turns the isomorphism `a` into an automorphism
   `αH` of `H` with `αH ≫ h = h ≫ α`. By induction, `αH ^ n ≫ h = h ≫ α ^ n` for every `n`;
   with `α ^ m = 1` and cancellation of `h`, `αH ^ m = 1`.
4. **The point `s` in `H`.** Inner automorphisms of the commutative group `T₀` are trivial,
   so `innerIso_hom_comp` gives `i₀ ≫ Int(s) = i₀`; thus `i₀` lifts to `C`, and since a
   torus is connected (`IsTorus.connectedSpace`) the lift factors through the identity
   component (`IdentityComponent.factor`), giving `i₀H : T₀ ⟶ H` with `i₀H ≫ h = i₀`. Put
   `sH = t₀ ≫ i₀H`, so that `sH ≫ h = s`. Its inner automorphism `Int(sH)` satisfies
   `Int(sH) ≫ h = h ≫ Int(s) = h`, so `Int(sH)` is the identity of `H`.
5. **The stable torus** (`exists_stableTorus_of_central`). The input statement applied to
   `H` and `αH` gives a maximal torus `j : T ⟶ H` and `β` with `β ≫ j = j ≫ αH`. The torus
   `T₀` maps to `H` through `i₀H`; `torusImageClosedTorusStatement` gives a closed torus of
   `H` through which `i₀H` factors, and `exists_maximalTorus_extension_of_finiteType`
   enlarges it to a maximal torus `jM : M ⟶ H`, so `sH` lies in the image of `jM`. By
   `maximalTorusConjugacy` there are a `K`-point `g` of `H` and an isomorphism `φ : M ≅ T`
   with `jM ≫ Int(g) = φ ≫ j`. Since `Int(sH)` is the identity, `sH` commutes with `g`, so
   `sH ≫ Int(g) = sH`, and therefore `sH` lies in the image of `j`.
6. **Conclusion.** The torus `T` with the closed subgroup `j ≫ h` of `G` and `β` satisfies
   the conclusion: `T` is a torus and `j ≫ h` a closed subgroup (`IsClosedSubgroup.comp`),
   `β ≫ j ≫ h = j ≫ αH ≫ h = (j ≫ h) ≫ α`, and `s = sH ≫ h` lies in the image of `j ≫ h`.

The proof uses only that `G` is smooth and affine, which `IsConnectedReductive G` provides;
the identity component of the centralizer is not shown to be reductive, which the input
statement does not require.

## Mathematical origin

The argument follows the derivation recorded in
[`FiniteOrderStableTorusStatement`](FiniteOrderStableTorusStatement.md): pass to the
identity component of the centralizer of `s`, in which `s` is central, apply Steinberg's
Theorem 7.5 (R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc.
80 (1968)) to the restriction of `α`, and use that a central point lying in one maximal torus
lies in every maximal torus because maximal tori are conjugate.
