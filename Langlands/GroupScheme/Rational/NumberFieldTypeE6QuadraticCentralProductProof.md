# The central `A₂` product for `E₆` Levi subgroups on quadratic covers

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductProof`.

The theorem `numberFieldTypeE6QuadraticLeviCentralProduct` proves
`NumberFieldTypeE6QuadraticLeviCentralProductStatement.{u}`
([`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md))
in every universe `u`:

```lean
theorem numberFieldTypeE6QuadraticLeviCentralProduct :
    NumberFieldTypeE6QuadraticLeviCentralProductStatement.{u}
```

Under the hypotheses of the statement (`G` simply connected and absolutely almost-simple of type
`E₆` over a number field `F`, the vertices `α₂` and `α₄` distinguished over a finite Galois
extension `E/F`, and `t : C ⟶ G` with `IsQuadraticOppositeMinimalParabolicLevi E t`), the
theorem gives a group `D` over `F` with homomorphisms `C ⟶ D ⟶ G` composing to `t` and a
central isogeny `X ⟶ D` from a simply connected group `X` that is a finite product of Weil
restrictions of simply connected absolutely almost-simple groups of type `A₂`, whose kernel
points over fields have cube one.

**Source.** V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994),
registered as `platonov-rapinchuk-1994-algebraic-groups-number-theory`, §6.8, printed
pp. 383–384: for the Levi subgroup `C₁` of a parabolic subgroup of type `Π ∖ {α₂, α₄}`, the
groups `H = [C₁, C₁]` of type `A₂ × A₂` and the simply connected type `A₂` complement `B`
generate `D = HB ⊇ C₁`. The Markdown of the statement module compares the statement with the
source.

## The proof

The proof is a single application of
`numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction`
([`Rational.NumberFieldTypeE6QuadraticCentralProductReduction`](NumberFieldTypeE6QuadraticCentralProductReduction.md)),
which derives the statement from five statements. Each is supplied by a theorem proving it in
universe `u`:

| Input statement | Theorem | Module |
| --- | --- | --- |
| `NumberFieldTypeE6QuadraticLeviEnlargementStatement` | `numberFieldTypeE6QuadraticLeviEnlargement` | [`Rational.NumberFieldTypeE6QuadraticLeviEnlargementProof`](NumberFieldTypeE6QuadraticLeviEnlargementProof.md) |
| `TypeE6StandardLeviComplementStatement` | `typeE6StandardLeviComplement` | [`Rational.TypeE6StandardLeviComplementProof`](TypeE6StandardLeviComplementProof.md) |
| `SimplyConnectedTensorStatement` | `simplyConnectedTensor` | [`Rational.SimplyConnectedTensorProof`](SimplyConnectedTensorProof.md) |
| `SimplyConnectedTypeA2PowerWeilProductStatement` | `simplyConnectedTypeA2PowerWeilProduct` | [`Rational.TypeA2PowerWeilProductProof`](TypeA2PowerWeilProductProof.md) |
| `SimplyConnectedTypeA2PowerCenterCubeStatement` | `simplyConnectedTypeA2PowerCenterCube` | [`Rational.TypeA2PowerCenterCubeProof`](TypeA2PowerCenterCubeProof.md) |

In the order of the reduction:

1. **Levi enlargement.** `t` factors through a closed connected reductive subgroup
   `c₁ : C₁ ⟶ G` over `F` whose base change to `E` is the centralizer of a cocharacter `ν` of
   the maximal split torus of an `E₆`-numbered Tits index of `G_E`, pairing positively with
   `α₂` and `α₄` and trivially with the other simple roots. Over an algebraic closure `C₁` is a
   Levi subgroup of type `Π ∖ {α₂, α₄}`, the source's Levi subgroup.
2. **Standard Levi complement.** For this `C₁` there are commuting closed simply connected
   subgroups `H` and `A` of `G` over `F`, whose Dynkin diagrams are disjoint unions of copies
   of `A₂`, such that every closed subgroup containing `H` and `A` contains `C₁`.
3. **Central product.** The reduction takes `D` to be the image of the multiplication map
   `H × A ⟶ G`, which is a central isogeny onto `D` since its kernel is finite and central.
   `C₁` lies in `D`, so `t` factors through `D`.
4. **Simple connectedness and Weil product.** `H × A` is simply connected by
   `simplyConnectedTensor`, and `simplyConnectedTypeA2PowerWeilProduct` decomposes `H` and `A`
   as finite products of Weil restrictions of simply connected absolutely almost-simple groups
   of type `A₂`; the reduction combines the two decompositions.
5. **Kernel.** A point of the kernel of `H × A ⟶ D` has its two coordinates in the centres of
   `H` and `A`, and `simplyConnectedTypeA2PowerCenterCube` says that central points of such
   groups have cube one.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
