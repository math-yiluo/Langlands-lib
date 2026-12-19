# Reduction of the component-group statement to Jordan components and stable tori

The module `Langlands.GroupScheme.FiniteOrderFixedComponentReduction` proves the conditional theorem

```
theorem finiteOrderFixedComponent_of_jordanComponents_of_stableTorus
    (hJ : JordanComponentsStatement.{u}) (hS : FiniteOrderStableTorusStatement.{u}) :
    FiniteOrderFixedComponentStatement.{u}
```

The two propositions `Langlands.GroupScheme.JordanComponentsStatement` and
`Langlands.GroupScheme.FiniteOrderStableTorusStatement` are explicit premises. This module does
not prove them. Their statement pages give their mathematical content and sources. The
conclusion is the unchanged proposition `Langlands.GroupScheme.FiniteOrderFixedComponentStatement`.
Let `G` be a connected reductive group over a field `k` of characteristic zero, and let `α` be an
automorphism of `G` with `α ^ m = 1`. Let `j : C ⟶ G` be a smooth closed subgroup representing
the fixed-point functor of `α`. Then a point `c ∈ C(k)` with `c ^ ℓ ∈ C⁰(k)`, for a prime `ℓ`
coprime to `m`, lies in `C⁰(k)`.

## Route

The proof differs from the route through Steinberg's theorem on fixed points of semisimple
automorphisms in simply connected groups and through Galois cohomology. It shows directly that
`c ^ m ∈ C⁰(k)` for **every** `c ∈ C(k)`. So the component group `π₀(G^α)(k)` has exponent
dividing `m`. The statement then follows by Bézout. The steps are as follows.

1. **Bézout** (`mem_of_pow_mem_of_pow_mem`). In any group, if `x ^ ℓ` and `x ^ m` lie in a
   subgroup `H` and `ℓ` is coprime to `m`, then `x ∈ H`. Write
   `1 = ℓ * gcdA ℓ m + m * gcdB ℓ m` and take integer powers. The main theorem applies this to
   the subgroup `range (rationalPoints.map (identityComponentι C))` of `C(k)`. It also notes that
   `m ≠ 0`, because a prime is not coprime to `0`.

2. **The norm map on a stable torus** (`exists_identityComponent_pow_of_stable`). This step
   works over any field `K`. Let `A` be a connected commutative group scheme. Let
   `i : A ⟶ G` be a monomorphism and `β : A ⟶ A` an endomorphism with `β ≫ i = i ≫ α`. Let
   `a ∈ A(K)` be a point whose image `i(a)` is fixed by `α`. Then `i(a) ^ m` is the image of a
   point of `C⁰(K)`. Proof:
   - Put `p n = β ^ n`, computed in the ring of endomorphisms of the commutative group scheme
     `A`, and `N = ∑_{n < m} p n`.
   - From `α ^ m = 1` and the injectivity of `i`, one gets `p m = 1`. Hence `N ≫ β = N`, by
     shifting the summation index.
   - So `N ≫ i` is a homomorphism `A ⟶ G` whose image is fixed by `α`. It lifts through `j` by
     `SubgroupFunctor.IsRepresentedBy.liftOfLE`. Since `A` is connected, the lift factors
     through the identity component (`IdentityComponent.factor`).
   - Each `p n` fixes `a`, because `i(a)` is fixed by every power of `α` (`comp_pow_asIso_hom`).
     Evaluating the sum at `a` (`GroupScheme.evalHom`) therefore gives `N(a) = a ^ m`.

3. **The geometric case** (`pow_mem_identityComponent_of_isAlgClosed`). This step works over an
   algebraically closed field `K` of characteristic zero.
   - Apply `JordanComponentsStatement` to `j(c)`. This gives `j(c) = s * u` with `s`, `u`
     commuting. Here `s` lies in the image of a torus. Both `s` and `u` lie in `C(K)`, and
     `u` lies in `C⁰(K)`. In particular, `s` is fixed by `α`.
   - `FiniteOrderStableTorusStatement`, applied to `s`, gives an `α`-stable closed torus `A`
     through `s`.
   - Step 2 then puts `s ^ m` in `C⁰(K)`. Hence `c ^ m = s ^ m * u ^ m ∈ C⁰(K)`.

4. **Descent from the algebraic closure** (`pow_mem_identityComponent`). Let
   `K = AlgebraicClosure k` and `b : Spec K ⟶ Spec k`.
   - The base change of `G` is connected reductive
     (`IsConnectedReductive.baseChange_toAlgebraicClosure`). The base change of `α` still has
     order dividing `m`.
   - The fixed subgroup commutes with base change (`endomorphismFixedSubgroup_baseChange`). So
     the base change of `j` represents the fixed subgroup of the base change of `α`. It stays a
     smooth affine closed subgroup.
   - Step 3, applied to the image of `c` in `C_K(K)` under `baseChangePointsEquiv`, gives a
     point of `(C_K)⁰(K)` with the right image. Via
     `IdentityComponent.baseChangeIso_inv_comp`, this point shows that the composite
     `Spec K ⟶ Spec k ⟶ C` of `c ^ m` factors through `C⁰ ⟶ C`.
   - `Spec k` has a single point, so the set-theoretic image of `c ^ m` lies in that of the
     open immersion `C⁰ ⟶ C`. `FiniteEtaleImage.liftOver` then lifts `c ^ m` to `C⁰(k)`.

## Scope

- The theorem keeps the universe `u` of its inputs and output. It introduces no hypothesis
  beyond those of the target proposition.
- The premises are needed only over algebraically closed fields of characteristic zero, and
  only for connected reductive groups.
- Steps 1, 2 and 4 hold without characteristic assumptions. Characteristic zero enters only
  through the premises.
- The proof yields the exponent `m` for the rational points of the component group. This is
  stronger than the bound coprime to `ℓ` that the target needs.
