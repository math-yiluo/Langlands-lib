# Reduction of the type `E₆` central product statement

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductReduction`.

The module reduces `NumberFieldTypeE6QuadraticLeviCentralProductStatement`
([`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md))
to two statements about groups of type `E₆` and the three statements of
[`Rational.TypeA2PowerWeilProduct`](TypeA2PowerWeilProduct.md). It contains:

- the statement `NumberFieldTypeE6QuadraticLeviEnlargementStatement.{u}` (a `Prop`): under the
  hypotheses of the central product statement, `t : C ⟶ G` factors through a closed connected
  reductive subgroup `C₁` of `G` over `F` that becomes, over `E`, the centralizer of a
  cocharacter of the maximal split torus singling out the simple roots `α₂` and `α₄`;
- the statement `TypeE6StandardLeviComplementStatement.{u}` (a `Prop`): such a subgroup `C₁`
  lies in every closed subgroup containing two commuting closed simply connected subgroups `H`
  and `A`, whose Dynkin diagrams are disjoint unions of copies of `A₂`;
- the definition `TypeA2WeilProduct.tensor`: decompositions of `X` and `Y` as finite products
  of Weil restrictions of simply connected groups of type `A₂` give one of `X × Y`;
- the theorem `nonempty_typeA2CentralIsogenyFactorization_of_commuting`: commuting closed
  simply connected subgroups `H` and `A` as above, such that `t` factors through every closed
  subgroup containing both, give a `TypeA2CentralIsogenyFactorization t`;
- the theorem `numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction`: the two statements
  above and the three statements of `Rational.TypeA2PowerWeilProduct` imply
  `NumberFieldTypeE6QuadraticLeviCentralProductStatement`, in every universe `u`.

The module states the two type `E₆` statements and does not prove them; it proves the two
theorems.

## Lean statements

```lean
def TypeE6StandardLeviComplementStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [IsGalois F K] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsSimplyConnected G →
    ∀ (d : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
      (e : d.Vertex ≃ Fin 6), (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) →
    ∀ (C₁ : GroupScheme (Spec (CommRingCat.of F))) (c₁ : C₁ ⟶ G),
      IsClosedSubgroup c₁ → IsConnectedReductive C₁ →
    ∀ (ν ν₁ ν₃ : cocharacterLattice d.splitTorus) (m m₁ m₃ : ℤ), 0 < m → 0 < m₁ → 0 < m₃ →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν =
        if e a ∈ shortArmAndCenter then m else 0) →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν₁ =
        if e a = 1 then m₁ else 0) →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν₃ =
        if e a = 3 then m₃ else 0) →
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.splitInclusion)).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c₁) →
      ∃ (H A : GroupScheme (Spec (CommRingCat.of F))) (h : H ⟶ G) (b : A ⟶ G)
        (hh : IsClosedSubgroup h) (hb : IsClosedSubgroup b),
        IsSimplyConnected H ∧ IsSimplyConnected A ∧
        (∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ H.X) (y : T ⟶ A.X),
          Commute (x ≫ h.hom.hom) (y ≫ b.hom.hom)) ∧
        (∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsClosedSubgroup i →
          (∃ h' : H ⟶ D, h' ≫ i = h) → (∃ b' : A ⟶ D, b' ≫ i = b) →
            ∃ c' : C₁ ⟶ D, c' ≫ i = c₁) ∧
        (haveI := hh.isAffineHom
         haveI := hh.locallyOfFiniteType
         ∃ (dH : TitsIndexData H) (J : Type u), dH.IsTypeA2Power J) ∧
        (haveI := hb.isAffineHom
         haveI := hb.locallyOfFiniteType
         ∃ (dA : TitsIndexData A) (J : Type u), dA.IsTypeA2Power J)

def NumberFieldTypeE6QuadraticLeviEnlargementStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 6),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b)) →
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E],
      (∀ [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom]
        [LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom]
        (d' : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F E)).obj G))
        (e' : d'.Vertex ≃ Fin 6),
        (∀ a b, d'.cartan a b = CartanMatrix.E 6 (e' a) (e' b)) →
        e'.symm 1 ∈ d'.distinguishedVertices ∧ e'.symm 3 ∈ d'.distinguishedVertices) →
      ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (t : C ⟶ G),
        IsQuadraticOppositeMinimalParabolicLevi E t →
        ∃ (C₁ : GroupScheme (Spec (CommRingCat.of F))) (c₁ : C₁ ⟶ G) (f : C ⟶ C₁),
          IsClosedSubgroup c₁ ∧ IsConnectedReductive C₁ ∧ f ≫ c₁ = t ∧
          ∃ (d' : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F E)).obj G))
            (e' : d'.Vertex ≃ Fin 6) (ν ν₁ ν₃ : cocharacterLattice d'.splitTorus)
            (m m₁ m₃ : ℤ),
            (∀ a c, d'.cartan a c = CartanMatrix.E 6 (e' a) (e' c)) ∧
            0 < m ∧ 0 < m₁ ∧ 0 < m₃ ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν =
              if e' a ∈ shortArmAndCenter then m else 0) ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν₁ =
              if e' a = 1 then m₁ else 0) ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν₃ =
              if e' a = 3 then m₃ else 0) ∧
            (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d'.splitInclusion)).IsRepresentedBy
              ((GroupScheme.baseChange (algebraBaseMap F E)).map c₁)

theorem numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction
    (hlevi : NumberFieldTypeE6QuadraticLeviEnlargementStatement.{u})
    (hcomp : TypeE6StandardLeviComplementStatement.{u})
    (htensor : SimplyConnectedTensorStatement.{u})
    (hweil : SimplyConnectedTypeA2PowerWeilProductStatement.{u})
    (hcube : SimplyConnectedTypeA2PowerCenterCubeStatement.{u}) :
    NumberFieldTypeE6QuadraticLeviCentralProductStatement.{u}
```

## Conventions

- **Numbering.** `CartanMatrix.E 6` numbers the `E₆` diagram as the chain `0 — 2 — 3 — 4 — 5`
  with `1` attached to `3`; vertex `i` is Bourbaki's `α_{i+1}`. So `1` and `3` are `α₂` (the
  end of the short arm) and `α₄` (the branch vertex), and `shortArmAndCenter = {1, 3}`
  ([`LinearAlgebra.CartanE6ComplementaryTypeA2`](../../LinearAlgebra/CartanE6ComplementaryTypeA2.md)).
  The other four vertices form the two `A₂` chains `{0, 2}` (`α₁, α₃`) and `{4, 5}`
  (`α₅, α₆`).
- **Tits index data and pairings.** For `d : TitsIndexData G_K`
  ([`Reductive.TitsIndex`](../Reductive/TitsIndex.md)), `d.splitTorus` is a maximal split
  torus of `G_K`, `d.rootRestriction a` is the restriction of the absolute simple root `a` to
  it and `latticePairing` is the pairing of characters with cocharacters. For a cocharacter
  `ν` of the split torus, the pairing of an absolute root `α = Σ nₐ a` with `ν` is
  `Σ nₐ ⟨a|_S, ν⟩`. The three pairing hypotheses (or conclusions) say:
  `ν` pairs to `m > 0` with `α₂` and `α₄` and to `0` with the other simple roots, `ν₁` pairs
  to `m₁ > 0` with `α₂` only, and `ν₃` to `m₃ > 0` with `α₄` only. So `ν`, `ν₁` and `ν₃` are
  positive multiples of `ϖ₂∨ + ϖ₄∨`, `ϖ₂∨` and `ϖ₄∨`, the fundamental coweights, viewed as
  cocharacters of a maximal torus containing the split torus. Their existence forces `α₂` and
  `α₄` to be distinguished, with different restrictions. Conversely, when `α₂` and `α₄` are
  distinguished, suitable positive multiples of these coweights are cocharacters of the split
  torus: the coweights are orthogonal to the anisotropic simple roots and fixed by the star
  action, as `α₂` and `α₄` are fixed by every automorphism of the `E₆` diagram.
- **Levi subgroups.** `Dynamic.centralizer λ` is the centralizer of a cocharacter `λ` of `G_K`
  as a subgroup functor, and `IsRepresentedBy` says that it is represented by the base change
  of `c₁ : C₁ ⟶ G`. The roots of the centralizer of `ν` are the roots `α = Σ nₐ a` with
  `m (n₁ + n₃) = 0`, that is, `n₁ = n₃ = 0` (the coefficients of a root have one sign); so,
  over an algebraic closure, `C₁` is a Levi subgroup of type `Π ∖ {α₂, α₄}`, whose derived
  group has type `A₂ × A₂`.
- **Containment.** In `TypeE6StandardLeviComplementStatement`, the condition on `C₁` reads:
  for every closed subgroup `i : D ⟶ G` through which `h` and `b` factor, `c₁` factors through
  `i`. This says `C₁ ⊆ D` whenever `H, A ⊆ D`.
- **Types of `H` and `A`.** Both are required to have actual Tits index data whose Dynkin
  diagram is a disjoint union of copies of `A₂` (`TitsIndexData.IsTypeA2Power`,
  [`Rational.TypeA2PowerWeilProduct`](TypeA2PowerWeilProduct.md)); in the construction below
  `H` has two blocks and `A` one.
- **The quadratic Levi subgroup.** `IsQuadraticOppositeMinimalParabolicLevi E t`
  ([`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md))
  says that `[E : F] = 2`, `t` is a closed subgroup and `C_E = P ∩ σ(P)` is a Levi subgroup of a
  minimal parabolic subgroup `P` of `G_E`, `σ` the nonidentity automorphism of `E/F`.

## The two type `E₆` statements and their source

**Source.** V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994),
registered as `platonov-rapinchuk-1994-algebraic-groups-number-theory` (printed page `p` is
the one-based PDF page `p + 10`), §6.8, printed pp. 383–384. For the Hasse principle for
groups of type `E₆` the source takes a parabolic subgroup `P` of `G_L` in the class of the
standard parabolic `P_Δ`, `Δ = Π ∖ {α₂, α₄}`, with `C = P ∩ σ(P)` its reductive part, and
puts `H = [C, C]`, simply connected of type `A₂ × A₂` with simple systems `{α₁, α₃}` and
`{α₅, α₆}`; "the centralizer `B = Z_G(H)` is a simply connected simple group of type `A₂`
corresponding to the system `{α₂, μ}`" (`μ` the maximal root), and `D = HB ⊇ C`. Below, the
source's `C` is called `C₁`, and the source's `B` is called `A` in Lean.

**`NumberFieldTypeE6QuadraticLeviEnlargementStatement`.** Under the hypotheses of
`NumberFieldTypeE6QuadraticLeviCentralProductStatement`, there are a closed connected
reductive subgroup `c₁ : C₁ ⟶ G` over `F` through which `t` factors (`f ≫ c₁ = t`), actual Tits
index data `d'` of `G_E` numbered by `CartanMatrix.E 6`, and cocharacters `ν`, `ν₁`, `ν₃` of its
maximal split torus with the pairings above, such that `(C₁)_E` represents the centralizer of
`ν`.

*Comparison (provenance: derived).* The source starts from a parabolic subgroup in the class of
`P_Δ`; here `C_E` is the Levi subgroup `Z_{G_E}(S)` of a minimal parabolic subgroup, `S` a
maximal `E`-split torus. The Markdown of
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md)
(section "The second statement", item "Minimal parabolic") derives the source's Levi subgroup
from `C`: since every automorphism of the `E₆` diagram fixes `α₂` and `α₄`, the identity
component `S₁` of the common kernel in `S` of the relative simple roots other than the
restrictions of `α₂` and `α₄` is `σ`-stable and descends to `F`, and `C₁ = Z_G(S₁)` is defined
over `F`, contains `C` and is of type `Π ∖ {α₂, α₄}` over an algebraic closure. The statement
records this with a Tits index `d'` of `G_E` whose split torus is `S` and with
`ν = c (ϖ₂∨ + ϖ₄∨)` for a positive integer `c` such that `ν` lies in the cocharacter lattice
of `S` (and then in that of `S₁`): the centralizer of `ν` has the same roots as `Z_G(S₁)`,
hence equals it. The cocharacters `ν₁ = c ϖ₂∨` and `ν₃ = c ϖ₄∨` are recorded as well; over an
algebraic closure their images generate the identity component of the centre of `C₁`.

**`TypeE6StandardLeviComplementStatement`.** Let `F` be a field of characteristic zero, `K/F`
a finite Galois extension, `G` simply connected over `F` with actual Tits index data `d` of
`G_K` numbered by `CartanMatrix.E 6`, and `c₁ : C₁ ⟶ G` a closed connected reductive subgroup
whose base change to `K` represents the centralizer of a cocharacter `ν` as above, with
cocharacters `ν₁`, `ν₃` as above. Then there are closed simply connected subgroups
`h : H ⟶ G` and `b : A ⟶ G` over `F` whose points commute, such that every closed subgroup
containing `H` and `A` contains `C₁`, and whose Dynkin diagrams are disjoint unions of copies
of `A₂`.

*Comparison (provenance: derived).* The groups are the source's: `H = [C₁, C₁]` and `A` the
identity component of `Z_G(H)`, both defined over `F` because `C₁` is. The Markdown of
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md)
(section "The second statement", item "The subgroups `H`, `B` and `D`") explains why `H` is
simply connected of type `A₂ × A₂` and `A` is simply connected of type `A₂`, with maximal torus
the identity component `Z(C₁)°` of the centre of `C₁`, and why the source's `Z_G(H)` is to be
read as its identity component. The points of `A` commute with those of `H` by definition of
the centralizer. Containment: `C₁ = H · Z(C₁)°` as `C₁` is connected reductive, and
`Z(C₁)° ⊆ A`; so a closed subgroup `D` containing `H` and `A` contains `C₁` (over an algebraic
closure, and so as schemes, `C₁` being smooth and `D` closed). The statement keeps only what
the central product construction uses: commuting, containment and the types of `H` and `A`.
The hypotheses on `ν₁` and `ν₃` give cocharacters spanning `Z(C₁)°` over an algebraic closure.

## The construction of the factorization

`nonempty_typeA2CentralIsogenyFactorization_of_commuting` assumes the three statements of
`Rational.TypeA2PowerWeilProduct` and takes `t : C ⟶ G`, closed simply connected subgroups
`h : H ⟶ G` and `b : A ⟶ G` whose points commute and whose Dynkin diagrams are disjoint unions
of copies of `A₂`, and the property that `t` factors through every closed subgroup through
which `h` and `b` factor. It builds a `TypeA2CentralIsogenyFactorization t` as follows.

1. `μ = commutingSubgroupMultiplicationHom h b hc : H × A ⟶ G` is the multiplication map
   `(x, y) ↦ h(x) b(y)`, a homomorphism as the images commute
   ([`Reductive.CommutingMultiplication`](../Reductive/CommutingMultiplication.md)).
2. `affineHomImage` (the proof of `AffineHomImageStatement`) factors `μ = q ≫ i` with
   `i : D ⟶ G` a closed subgroup, `D` affine and locally of finite type, and `q : H × A ⟶ D` an
   fppf quotient by the kernel of `μ`.
3. The kernel of `μ` is finite (`kernel_commutingSubgroupMultiplicationHom_isFinite`, as the
   semisimple groups `H` and `A` have finite centres) and central
   (`isCentral_kernelι_commutingSubgroupMultiplicationHom`), so
   `RelativeRoot.IsFppfQuotient.isCentralIsogeny_of_finite_subgroup` makes `q` a central
   isogeny.
4. `h` and `b` factor through `i` as `(x ↦ (x, 1)) ≫ q` and `(y ↦ (1, y)) ≫ q`
   (`SimpleFactor.lift_zero_comp_commutingSubgroupMultiplicationHom` and
   `SimpleFactor.lift_zero_left_comp_commutingSubgroupMultiplicationHom`), so the hypothesis
   gives `l : C ⟶ D` with `l ≫ i = t`.
5. The factorization has `target = D`, `inclusion = i`, `leviMap = l`, `source = H × A` and
   `isogeny = q`. It is simply connected by `SimplyConnectedTensorStatement`, and its
   `TypeA2WeilProduct` is `TypeA2WeilProduct.tensor` of the decompositions of `H` and `A`
   given by `SimplyConnectedTypeA2PowerWeilProductStatement`.
6. `kernel_cube`: a point `x = (x₁, x₂)` of `H × A` over a field with `q x = 1` has `μ x = 1`.
   Then `x₁` lies in the centre of `H` and `x₂` in the centre of `A`
   (`commutingSubgroupMultiplication_left_mem_center` and
   `commutingSubgroupMultiplication_right_mem_center`), so `x₁ ^ 3 = 1` and `x₂ ^ 3 = 1` by
   `SimplyConnectedTypeA2PowerCenterCubeStatement`, and `x ^ 3 = 1` componentwise.

In the source, the proof of Lemma 6.33 (Platonov and Rapinchuk, §6.8, printed p. 384) uses that
the order of `H ∩ B` divides `|Z(B)| = 3`. The reduction uses neither this divisibility nor an
exact order: `kernel_cube` uses only the cube identities in the centres of `H` and `A`, which the
centre statement supplies. That the kernel of `H × B → HB` has order exactly `3` over an
algebraically closed field is a separate cocharacter-lattice index computation, explained in the
Markdown of
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md);
it is not used here.

`TypeA2WeilProduct.tensor` indexes the combined decomposition by the disjoint union of the two
index sets; its isomorphism is the product of the two isomorphisms followed by
`finiteProductSumIso`, which splits a product over a disjoint union.

`numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction` applies
`NumberFieldTypeE6QuadraticLeviEnlargementStatement` to the data of the central product
statement, then `TypeE6StandardLeviComplementStatement` with `K = E` to the resulting `C₁`
(`F` has characteristic zero as a number field), and finally
`nonempty_typeA2CentralIsogenyFactorization_of_commuting`: for a closed subgroup `i : D ⟶ G`
containing `H` and `A`, the containment gives `c' : C₁ ⟶ D` with `c' ≫ i = c₁`, and
`f ≫ c'` factors `t` through `i`.

## Imports

- [`Rational.TypeA2PowerWeilProduct`](TypeA2PowerWeilProduct.md), for the three generic
  statements and, through its import, the target statement.
- [`AffineHomImageProof`](../AffineHomImageProof.md), for `affineHomImage`.
- [`CentralIsogeny.FiniteKernelQuotient`](../CentralIsogeny/FiniteKernelQuotient.md), for
  central isogenies from quotients by finite central subgroups.
- [`Reductive.CommutingMultiplicationFiniteCenters`](../Reductive/CommutingMultiplicationFiniteCenters.md)
  and [`Reductive.CommutingMultiplicationKernel`](../Reductive/CommutingMultiplicationKernel.md),
  for the kernel of the multiplication map.
- [`Reductive.SimpleFactorPresentation`](../Reductive/SimpleFactorPresentation.md), for the
  restrictions of the multiplication map to the two factors.
- [`SimplyConnected.AlmostSimpleProduct`](../SimplyConnected/AlmostSimpleProduct.md), for
  `finiteProductSumIso`.
- [`Dynamic.RepresentedStructure`](../Dynamic/RepresentedStructure.md) and
  [`Dynamic.CentralizerReductiveTransport`](../Dynamic/CentralizerReductiveTransport.md), for
  dynamic centralizers and represented subgroup functors.
- [`LinearAlgebra.CartanE6ComplementaryTypeA2`](../../LinearAlgebra/CartanE6ComplementaryTypeA2.md),
  for `shortArmAndCenter`.
