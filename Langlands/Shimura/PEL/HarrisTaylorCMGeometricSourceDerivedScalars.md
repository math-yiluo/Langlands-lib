# Derived scalar comparisons for exact geometric CM source diagrams

This internal construction places the actual scalar-restricted quotient
coefficient source diagram in any integer degree of its unbounded derived
category. It compares that object with the existing exact-derived integral
associated object, constructs its invariant-evaluation isomorphism, and proves
that the forward and inverse maps recover the particular ordinary
scalar comparison and evaluation. Every reduction in the reachable coefficient
diagram is retained.

## Modules

This module only imports. The declarations described on this page are in
ten modules, which it imports directly or through one another:

- [`HarrisTaylorCMGeometricSourceDerivedScalarsDefs`](HarrisTaylorCMGeometricSourceDerivedScalarsDefs.md):
  the three definitions, together with
  `cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_trivialization`;
- [`HarrisTaylorCMGeometricSourceDerivedScalarsIsoHom`](HarrisTaylorCMGeometricSourceDerivedScalarsIsoHom.md)
  and [`HarrisTaylorCMGeometricSourceDerivedScalarsIsoInv`](HarrisTaylorCMGeometricSourceDerivedScalarsIsoInv.md):
  the forward and inverse formulas for the scalar comparison;
- [`HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationEq`](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationEq.md):
  the whole-isomorphism equality for the evaluation;
- [`HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHom`](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHom.md)
  and [`HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInv`](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInv.md):
  the forward and inverse formulas for the evaluation;
- [`HarrisTaylorCMGeometricSourceDerivedScalarsIsoHomAssoc`](HarrisTaylorCMGeometricSourceDerivedScalarsIsoHomAssoc.md),
  [`HarrisTaylorCMGeometricSourceDerivedScalarsIsoInvAssoc`](HarrisTaylorCMGeometricSourceDerivedScalarsIsoInvAssoc.md),
  [`HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHomAssoc`](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHomAssoc.md)
  and [`HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInvAssoc`](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInvAssoc.md):
  the `@[reassoc]` variants of these four formulas.

## Inputs and provenance

The arithmetic and geometric input is unchanged from
[HarrisTaylorCMGeometricSourceDerived](HarrisTaylorCMGeometricSourceDerived.md)
and
[HarrisTaylorCMGeometricSourceChange](HarrisTaylorCMGeometricSourceChange.md).
All arithmetic, scheme, group and module carriers have universe zero. It
consists of the totally real number field E; the CM number field F quadratic
over E; `D : CentralSimpleUnitaryData E F A n`, with the displayed algebra
structures and scalar towers; A finite over ℚ; an imaginary quadratic field L
embedded in F with a fixed complex embedding; and the compatible Harris
signature charts C. The coefficient input is a number field K, a
finite-dimensional K-module W, an algebraic representation ρ of
`D.rationalInvolution.baseChange K` on W, a rational finite place p, a small CM
level U, and a natural m with `hm : m ≠ 0`.

The following premises remain explicit:

- The tensor pullback comparison, composition, unit, associativity, left-unitor
  and symmetry statements.
- The Picard-zero pullback, Mumford bundle, universal base-change, dual abelian
  base-change naturality and polarization base-change statements.
- `RelativeFiniteWeilTransitionStatement`,
  `Global.RationalProfiniteIntegerAdeleComparison`, and
  `TorsionFiniteEtaleStatement`.
- The exact `CMRepresentabilityStatement` for these inputs,
  `RelativeDualSchemeExistenceStatement`,
  `RelativeDualSchemeGeometryStatement`, and
  `CMGeometricCoarseRigidity ... U.obj`.

Their Lean arguments have precisely the types and specialization in the two
linked predecessors. These modules construct the new maps from those
predecessors and prove their identities; they do not discharge the retained
premises.

Write

```text
X = (cmGeometricSchemeTower ... q).obj U,
J = Scheme.smallEtaleTopology X,
R = HarrisCoefficientIntegers K p,
Y = cmHarrisGeometricCoefficientEtaleDiagram ...,
M = cmHarrisCoefficientDiagram D ρ p U m hm.
```

R is the full product of integral coefficient rings at all places of K above
p. M is the unchanged full stable-lattice quotient diagram, with its original
residual group actions and reductions. Y is the actual full-kernel geometric
CM cover diagram, whose finite geometric torsor property has been proved
under the retained premises.

Fix `k : ℕᵒᵖ` and set

```text
S_k = Under k ⥤ Sheaf (J.over (Y.obj.obj k)) (ModuleCat R),
A_k = cmHarrisGeometricAssociatedCoefficientSourceSystem ... k,
B_k = cmHarrisGeometricAssociatedRestrictedCoefficientSourceSystem ... k,
T_k = cmHarrisGeometricConstantCoefficientSourceSystem ... k,
e_k : B_k ≅ A_k
    = cmHarrisGeometricAssociatedRestrictedCoefficientSourceIso ... k,
t_k : A_k ≅ T_k
    = cmHarrisGeometricAssociatedCoefficientSourceTrivialization ... k,
u_k : B_k ≅ T_k
    = cmHarrisGeometricAssociatedRestrictedCoefficientSourceTrivialization ... k.
```

B_k uses the direct quotient-ring associated sheaves restricted to the fixed
ring R. Its transitions are the existing transitions transported through the
actual component scalar comparisons. These isomorphisms satisfy
`u_k = e_k ≪≫ t_k`. They are the particular constructed maps, with every
coefficient reduction preserved.

An object of `Under k` is an outgoing arrow from k. Hence S_k contains the
entire reachable diagram, whose exponents are at most `k.unop`, including
exponent zero. These are sheaves on induced slices of the fixed site J.

The actual unbounded derived coefficient category is that of
`EquivariantDiagram (cmHarrisCoefficientGroups D ρ p U m hm) (ModuleCat R)`.
The modules retain independent `HasDerivedCategory` localization universes wC
for that category and wS for S_k. They use no additional coefficient or output
comparison hypothesis.

All new content is an internal categorical deduction from the two linked
predecessors and their imported
[HarrisTaylorCMGeometricAssociatedScalars](HarrisTaylorCMGeometricAssociatedScalars.md).
There is no new assertion attributed directly to external literature.

## Object and scalar comparison in any degree

For `d : ℤ`, write `s_d = DerivedCategory.singleFunctor S_k d` and let
`M_d` be the full coefficient diagram M placed in degree d. Write A_d and T_d
for the existing exact-derived associated and constant objects at M_d. Their
canonical single-degree comparisons are

```text
b_A : A_d ≅ s_d.obj A_k
    = cmHarrisGeometricAssociatedCoefficientSourceDerivedObjectIso ... k d,
b_T : T_d ≅ s_d.obj T_k
    = cmHarrisGeometricConstantCoefficientSourceDerivedObjectIso ... k d.
```

`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedObject ... k d`
constructs `B_d = s_d.obj B_k` in the actual category
`DerivedCategory.{wS} S_k`. This uses the existing ordinary B_k as a whole
diagram and the actual single-degree functor.

`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso ... k d`
is the scalar comparison

```text
e_d : B_d ≅ A_d = s_d.mapIso e_k ≪≫ b_A.symm.
```

Its `_hom` and `_inv` theorems prove the exact formulas

```text
e_d.hom = s_d.map e_k.hom ≫ b_A.inv,
e_d.inv = b_A.hom ≫ s_d.map e_k.inv.
```

Both are definitional equalities. Each is proved by a private lemma about an
arbitrary functor F and isomorphisms `i : X ≅ Y` and `a : A ≅ F.obj Y`, namely
`(F.mapIso i ≪≫ a.symm).hom = F.map i.hom ≫ a.inv` and
`(F.mapIso i ≪≫ a.symm).inv = a.hom ≫ F.map i.inv`, each proved by `rfl`, applied to
s_d, e_k and b_A. The `reassoc` attribute supplies the reassociated variants. They specify the particular scalar maps under the
canonical comparison, rather than only an unspecified isomorphism class.

## Derived evaluation and exact recovery

Let `t_d : A_d ≅ T_d` be the derived invariant-evaluation
isomorphism evaluated at M_d.
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization ... k d`
constructs

```text
u_d : B_d ≅ T_d = e_d ≪≫ t_d.
```

The theorem with suffix `_eq` proves the whole-isomorphism equality

```text
u_d = s_d.mapIso u_k ≪≫ b_T.symm.
```

Its implemented proof applies a private lemma about an arbitrary functor F,
isomorphisms `i : X ≅ Y`, `j : Y ≅ Z` and `q : X ≅ Z`, and isomorphisms
`a : A ≅ F.obj Y`, `b : T ≅ F.obj Z` and `e : A ≅ T`. From
`i.hom ≫ j.hom = q.hom` and `e.hom = a.hom ≫ F.map j.hom ≫ b.inv`, it proves
`(F.mapIso i ≪≫ a.symm) ≪≫ e = F.mapIso q ≪≫ b.symm`. Its proof applies
`Iso.ext`, cancels `a.inv ≫ a.hom`, and combines the mapped morphisms by
functoriality. The lemma is applied to s_d, e_k, t_k, u_k, b_A, b_T and t_d.
The first assumption is the definition `u_k = e_k ≪≫ t_k`. The second is the
single-degree recovery formula
`t_d.hom = b_A.hom ≫ s_d.map t_k.hom ≫ b_T.inv`.

The `_hom` and `_inv` theorems then recover

```text
u_d.hom = s_d.map u_k.hom ≫ b_T.inv,
u_d.inv = b_T.hom ≫ s_d.map u_k.inv.
```

They apply `Iso.hom` and `Iso.inv` to both sides of the proved
whole-isomorphism equality; the right sides are then the displayed composites
by definition. Finally,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_trivialization`
records `e_d ≪≫ t_d = u_d`, directly from the construction.

## Scope

These modules construct and compare the actual quotient coefficient objects in
every degree, at a fixed source cover k, with their entire reachable
coefficient diagrams. General coefficient systems with exponent-dependent
quotient rings require further scalar-restriction constructions. Compatibility
of these derived maps with change of source is a separate extension, proved in
`HarrisTaylorCMGeometricSourceDerivedScalarChange`. Arbitrary
scheme inverse-image comparisons, canonical-model identification, adic
completion and discharge of the geometric premises remain outside these modules.
