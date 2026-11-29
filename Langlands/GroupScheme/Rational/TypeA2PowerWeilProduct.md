# Simply connected groups whose Dynkin diagram is a disjoint union of copies of `A₂`

Module: `Langlands.GroupScheme.Rational.TypeA2PowerWeilProduct`.

The module contains one predicate and three statements (each a `Prop`) about simply connected
groups over a field whose absolute Dynkin diagram is a disjoint union of copies of `A₂`:

- the predicate `TitsIndexData.IsTypeA2Power d J`: the Dynkin diagram of the actual Tits index
  `d` is a disjoint union of copies of `A₂` indexed by `J`;
- `SimplyConnectedTensorStatement.{u}`: the direct product of two simply connected groups is
  simply connected;
- `SimplyConnectedTypeA2PowerWeilProductStatement.{u}`: a simply connected group whose diagram
  is a disjoint union of copies of `A₂` has a `TypeA2WeilProduct` decomposition, that is, it is
  a finite product of Weil restrictions of simply connected absolutely almost-simple groups of
  type `A₂`;
- `SimplyConnectedTypeA2PowerCenterCubeStatement.{u}`: in such a group every point of the
  centre has cube one.

The module states these three statements and does not prove them. They are the generic group
theoretic inputs of the reduction in
[`Rational.NumberFieldTypeE6QuadraticCentralProductReduction`](NumberFieldTypeE6QuadraticCentralProductReduction.md),
where they are applied to the groups `H` (of type `A₂ × A₂`) and `B` (of type `A₂`) of the
type `E₆` construction of Platonov and Rapinchuk, §6.8.

## Lean statements

```lean
def TitsIndexData.IsTypeA2Power {k : Type u} [Field k]
    {X : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom] (d : TitsIndexData X) (J : Type u) : Prop :=
  ∃ e : d.Vertex ≃ J × Fin 2, ∀ a b,
    ((e a).1 = (e b).1 → d.cartan a b = CartanMatrix.A 2 (e a).2 (e b).2) ∧
    ((e a).1 ≠ (e b).1 → d.cartan a b = 0)

def SimplyConnectedTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] (H K : GroupScheme (Spec (CommRingCat.of k))),
    IsSimplyConnected H → IsSimplyConnected K → IsSimplyConnected (H ⊗ K)

def SimplyConnectedTypeA2PowerWeilProductStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom], IsSimplyConnected X →
    ∀ (d : TitsIndexData X) (J : Type u), d.IsTypeA2Power J → Nonempty (TypeA2WeilProduct X)

def SimplyConnectedTypeA2PowerCenterCubeStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom], IsSimplyConnected X →
    ∀ (d : TitsIndexData X) (J : Type u), d.IsTypeA2Power J →
    ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X.X), x ∈ (center X).carrier T → x ^ 3 = 1
```

## Conventions

- **Tits index data.** `d : TitsIndexData X` consists of a Galois pinning of `X` over a
  separable closure of `k`, a maximal split torus and compatible positivity data
  ([`Reductive.TitsIndex`](../Reductive/TitsIndex.md)). `d.Vertex` is the set of simple
  vertices of the absolute based root datum and `d.cartan a b` is the integral Cartan pairing
  of the simple roots `a` and `b`. The predicate `IsTypeA2Power` concerns only these pairings,
  that is, the absolute Dynkin diagram; it says nothing about the star action or the split
  torus. Since `d.Vertex` is finite, the index type `J` of an `IsTypeA2Power` numbering is
  finite.
- **The predicate.** `d.IsTypeA2Power J` holds when there is a numbering
  `e : d.Vertex ≃ J × Fin 2` such that two vertices with the same block `j ∈ J` have the
  Cartan pairing of the corresponding vertices of `CartanMatrix.A 2` (diagonal `2`,
  off-diagonal `-1`), and two vertices in different blocks have Cartan pairing `0`. So the
  absolute Dynkin diagram is the disjoint union of `|J|` copies of `A₂`. For `J` a point this
  says that the diagram is `A₂`. In the construction of §6.8 of Platonov and Rapinchuk, inside
  an ambient group of type `E₆`, the group `H` has diagram `A₂ × A₂`, so `J` has two elements,
  and the group `B` has diagram `A₂`, so `J` has one element.
- **Simply connected.** `IsSimplyConnected X`
  ([`SimplyConnected.Basic`](../SimplyConnected/Basic.md)) says that `X` is semisimple and
  every central isogeny onto `X` from a semisimple group is an isomorphism.
- **Products.** `H ⊗ K` is the direct product of the group schemes `H` and `K` over
  `Spec k` (the cartesian monoidal product of group objects).
- **Weil product decompositions.** `TypeA2WeilProduct X`
  ([`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md))
  is an isomorphism of `X` with a finite product of Weil restrictions `R_{Bᵢ/k}(Hᵢ)`, where
  each `Bᵢ/k` is a finite field extension and each `Hᵢ` is an affine, locally finite-type,
  simply connected, absolutely almost-simple group over `Bᵢ` with actual Tits index data
  numbered by `CartanMatrix.A 2`.
- **Centre.** `center X` ([`Rational.Characters`](Characters.md)) is the centre as a subgroup
  functor: a point `x : T ⟶ X.X` is central when each of its restrictions commutes with every
  point of `X` over the same test scheme. The conclusion of the centre statement is
  `x ^ 3 = 1` for the cube in the group of `T`-points, for every test scheme `T` over
  `Spec k`.

## The statements and their sources

**`SimplyConnectedTensorStatement`.** If `H` and `K` are simply connected groups over a field
`k`, then so is `H × K`.

*Source.* Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory` (printed page `p` is the one-based
PDF page `p + 10`), §2.1.13, Theorem 2.6 (3) (printed p. 62): a semisimple group `G` is
simply connected if the character group `X(T)` of a maximal torus has a basis
`{λ_α : α ∈ Π}` of fundamental weights, that is, `w_α λ_β = λ_β - δ_{αβ} α` for the simple
roots `α, β ∈ Π`. This is the sufficiency direction only. For the converse direction the
comparison uses B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive groups*, second edition
(2015), registered as `conrad-gabber-prasad-2015-pseudo-reductive`, the proof of
Corollary A.4.11 (1) (printed pp. 500–501): by Theorem A.4.10 there, a connected semisimple
group over a separably closed field is simply connected if and only if the coroots generate the
cocharacter group `X∨`; and the formation of the simply connected central cover commutes with
extension of the base field.

*Comparison (provenance: derived).* Simple connectedness may be tested after extension to a
separable closure `kˢ`, by the base change compatibility of the simply connected central cover
in Corollary A.4.11 (1) of Conrad, Gabber and Prasad. Over `kˢ`, choose split maximal tori `T_H`
of `H` and `T_K` of `K`. Since the simple coroots form a basis of the root lattice of the dual
root system, the coroots generate `X∨(T)` exactly when the simple coroots form a basis of
`X∨(T)`, and then the dual basis of `X(T)` is the basis of fundamental weights. The root datum
of `H × K` relative to `T_H × T_K` is the direct sum of the root data of `H` and `K`, with simple
coroots the union of the two sets of simple coroots. So if `H` and `K` are simply connected, the
two bases of simple coroots give a basis of `X∨(T_H × T_K) = X∨(T_H) ⊕ X∨(T_K)` by simple
coroots, and `H × K` is simply connected (by the criterion of Corollary A.4.11 (1), or by
Theorem 2.6 (3) of Platonov and Rapinchuk applied to the dual basis). The statement is formulated
for the Library's definition of simply connected groups.

**`SimplyConnectedTypeA2PowerWeilProductStatement`.** If `X` is simply connected over `k` with
actual Tits index data `d` such that `d.IsTypeA2Power J`, then `X` has a
`TypeA2WeilProduct` decomposition.

*Source.* Conrad, Gabber and Prasad, Proposition A.5.14
(printed p. 519, proof on p. 520): a nontrivial connected semisimple simply connected group `G`
over a field `k` is isomorphic to `R_{k'/k}(G')` for a nonzero finite étale `k`-algebra `k'`
and a semisimple `k'`-group `G'` with absolutely simple fibres over the factor fields of `k'`.

*Comparison (provenance: derived).* Write `k' = ∏ᵢ Bᵢ` as a product of finite separable field
extensions of `k` and `G'ᵢ` for the fibre of `G'` over `Bᵢ`; then
`X ≃ ∏ᵢ R_{Bᵢ/k}(G'ᵢ)`. Over a separable closure `kˢ`, `X` is the product of the groups
`G'ᵢ ⊗_{Bᵢ, σ} kˢ` over all `i` and all `k`-embeddings `σ : Bᵢ → kˢ` (display (A.5.7) in the
proof), and these are its simple factors. Each simple factor is simply connected (Platonov and
Rapinchuk, Theorem 2.6 (2), printed p. 62: a simply connected group is the direct product of its
minimal connected normal subgroups, which are also simply connected) and its Dynkin diagram is
a connected component of that of `X`,
which is `A₂` by `IsTypeA2Power`. So each `G'ᵢ` is simply connected and absolutely almost
simple of type `A₂`, and an actual Tits index of `G'ᵢ` over `Bᵢ` has two vertices numbered by
`CartanMatrix.A 2`. The case `J = ∅` (and so `X` trivial) is included, with the empty product.

**`SimplyConnectedTypeA2PowerCenterCubeStatement`.** If `X` is simply connected over `k` with
actual Tits index data `d` such that `d.IsTypeA2Power J`, then every point `x` of `X` over a
test scheme `T` over `Spec k` that lies in the centre satisfies `x ^ 3 = 1`.

*Source.* Platonov and Rapinchuk, §2.1.13, the table of simply connected groups and their
centres (printed p. 64): the simply connected group of type `Aₙ` has the realization
`SL_{n+1}` and centre `ℤ/(n + 1)ℤ`, so `SL₃` and `ℤ/3ℤ` for type `A₂`; and Theorem 2.6 (2)
(printed p. 62).

*Comparison (provenance: derived).* The table describes the centre as a finite abstract group,
the group of points over an algebraically closed field of characteristic zero (or of
characteristic prime to `3`); the statement concerns the centre as a group functor, so the
comparison goes through the realization `SL₃` rather than through the cyclic group itself.
Over a separable closure `kˢ`, `X` is the direct product of its `|J|` minimal connected normal
subgroups (Theorem 2.6 (2)), which are simply connected and split of type `A₂`, hence each
isomorphic to `SL₃` (a split simply connected group is determined by its root datum). For every
`kˢ`-algebra `A`, the elements of `SL₃(A)` that are central after every base change of `A` are
the scalar matrices `λ I` with `λ ∈ A`, `λ³ = 1` (a matrix commuting with the elementary
matrices `1 + E_{ij}`, `i ≠ j`, is scalar, and a scalar matrix of determinant one has
`λ³ = 1`); so the scheme-theoretic centre of `SL₃` is `μ₃` in every characteristic, and the
centre of `X_{kˢ}` is the product of `|J|` copies of `μ₃`. In characteristic `3`, `μ₃` is an
infinitesimal group scheme of order `3` whose group of geometric points is trivial, so there
the cyclic description of the table holds for the order of the group scheme, not for its
geometric points; the identity `λ³ = 1` holds in every characteristic. Hence
`x³ = 1` for every central point `x` of `X` over a test scheme after base change to `kˢ`, and
the identity descends to `T` because `T ×_k kˢ → T` is faithfully flat and quasi-compact, so
`X(T) → X(T ×_k kˢ)` is injective. The statement records this identity for points of the
centre over every test scheme, which is how it is used in the reduction.

## Imports

- [`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md),
  for `TypeA2WeilProduct` and, through its imports, `TitsIndexData`, `IsSimplyConnected` and
  `center`.
