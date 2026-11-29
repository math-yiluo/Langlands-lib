# Commutative algebraic groups without abelian variety quotients are affine: statement

This module defines one proposition and proves nothing.

## `CommutativeAffinenessCriterionStatement`

`CommutativeAffinenessCriterionStatement.{u}` says: for every algebraically
closed field `k : Type u` and every commutative group scheme `G` over
`Spec k` (a `CommGroupScheme`) such that

1. the structure morphism `G.X.hom` is smooth and quasi-compact;
2. the underlying topological space of `G.X.left` is connected
   (`ConnectedSpace`);
3. for every abelian scheme `A` over `Spec k` (an `AbelianScheme`: a
   commutative group scheme whose structure morphism is smooth, proper and
   geometrically connected), every homomorphism of commutative group schemes
   `f : G ⟶ A.toCommGroupScheme` is zero, `f = 0`, for the additive group
   structure on homomorphisms of `CommGroupScheme`s,

the structure morphism `G.X.hom` is affine (`IsAffineHom`), i.e. `G` is an
affine scheme.

The universe `u` is arbitrary and the abelian schemes `A` in the hypothesis
range over the same universe. The hypothesis concerns homomorphisms only, not
arbitrary morphisms of schemes. Smoothness and quasi-compactness over `k` make
`G` of finite type over `k`; with connectedness and the rational point `e`,
`G` is a connected smooth `k`-group scheme, which is what Conrad calls an
algebraic group.

## Sources

- Brian Conrad, *A Modern Proof of Chevalley's Theorem on Algebraic Groups*,
  J. Ramanujan Math. Soc. 17 (2002), source ID
  `conrad-2002-chevalley-algebraic-groups`; page numbers are those of the
  author manuscript of April 2, 2002.
  - p.1: an algebraic group over `k` is a connected smooth `k`-group scheme,
    not necessarily affine; it is automatically separated, of finite type and
    geometrically integral. Linear algebraic groups are the affine algebraic
    groups; abelian varieties are the proper algebraic groups.
  - Lemma 2.4, p.4: over an algebraically closed field `k`, if every
    algebraic group over `k` having no non-constant maps (of `k`-schemes) to
    an abelian variety is linear algebraic, then Chevalley's theorem holds
    over `k`. That hypothesis is proved in Sections 3–5 (pp.4–11): from rational
    functions on `G` Conrad builds a representation `ρ : G → GL(W)` with
    trivial kernel on `k`-points, and concludes with Lemma 2.1 that `G` is
    affine.
  - Lemma 2.2, p.3: every morphism of `k`-schemes from an algebraic group to
    an abelian variety sending the identity to `0` is a homomorphism.

## Derived packaging

The statement is the hypothesis of Conrad's Lemma 2.4, as proved in his
Sections 3–5, specialized to commutative `G` and with the hypothesis phrased
through homomorphisms. These are formalization choices, not claims of the
source.

- Hypothesis on homomorphisms. If every homomorphism `G → A` is zero, then
  `G` has no non-constant morphism of `k`-schemes to an abelian variety `A`:
  for a morphism `φ : G → A`, the morphism `g ↦ φ(g) - φ(e)` sends `e` to `0`,
  so it is a homomorphism by Conrad's Lemma 2.2, hence zero, and `φ` is
  constant. Conversely, a constant homomorphism is zero. So the hypothesis
  here is equivalent to Conrad's, and the statement is the commutative case
  of his result.
- "Algebraic group" is encoded as a smooth, quasi-compact group scheme over
  `Spec k` with connected underlying space; separatedness and geometric
  integrality are not assumed, since Conrad notes they are automatic.
- "Abelian variety" is encoded as the Library's `AbelianScheme` over
  `Spec k`. Over an algebraically closed field, a connected proper smooth
  group scheme is geometrically connected, so this is the usual notion.
- "Linear algebraic" becomes `IsAffineHom G.X.hom`; over the affine base
  `Spec k` this says that the scheme `G.X.left` is affine.

This module does not prove that these encodings agree with Conrad's notions;
the statement takes them as its definitions.

## Related Library statements

`CommutativeChevalleyStatement` (module
`Langlands.AbelianScheme.CommutativeChevalleyStatement`) states Chevalley's
theorem for smooth connected commutative groups over algebraically closed
fields, with the same hypotheses on `G` as the present statement apart from
the condition on homomorphisms to abelian schemes. By Conrad's Lemma 2.4 the
present statement, together with the existence of quotients of commutative
groups by smooth closed subgroups, implies it. This module does not prove
that implication.
The theorem `commutativeChevalleyReduction` in
`Langlands.AbelianScheme.CommutativeChevalleyReduction` proves it, taking the
quotients from `exists_smooth_quotient_of_isCommMonObj` in
`Langlands.GroupScheme.SmoothCommutativeSubgroupQuotient`.
