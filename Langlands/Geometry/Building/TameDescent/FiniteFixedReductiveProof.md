# Proof: reductive neutral components of fixed groups of finite actions of invertible order

The theorem `Langlands.Geometry.Building.finiteFixedReductive.{u}` proves the Library
proposition `Langlands.Geometry.Building.FiniteFixedReductiveStatement.{u}`, imported from
[`FiniteFixedReductiveStatement`](FiniteFixedReductiveStatement.md), in every universe `u`, with
its statement unchanged and no additional hypotheses.

```lean
theorem finiteFixedReductive : FiniteFixedReductiveStatement.{u}
```

The proposition: let `H` be a connected reductive group over a field `k`, and let a finite
group `Θ`, of order invertible in `k`, act on `H` through `θ : Θ →* Aut H`. Then every closed
subgroup `c : C ⟶ H` representing the fixed points (`IsFixedPointRepresentation θ c`) is
smooth, and its identity component `identityComponent C` is connected reductive.

## Implemented proof

**Smoothness.** This is the Library theorem `smooth_of_isFixedPointRepresentation` (module
`CyclicFixedSmooth`), applied over the Noetherian ring `k`.

**Reductivity.** The proof follows the argument of Conrad–Gabber–Prasad, proof of Proposition
A.8.12 (where the acting group is of multiplicative type), with the constant group scheme `Θ`
in place of a diagonalizable group. The Library holds this argument for diagonalizable actions
(module `Langlands.GroupScheme.Torus.CocycleModelActionRelationSmoothProof` and
`MultiplicativeTypeCentralizerReductiveProof`). Here only the lifting step changes: averaging
over `Θ` replaces the diagonalizable fixed-point lifting.

1. **The constant action** (section `Action`). `constantAction θ` is the action of the constant
   group scheme `ConstantFinite.group (Spec k) Θ` on `H`. On the summand labelled `t` it is the
   automorphism `θ t`; it is assembled with `ConstantFinite.extend`. A point is fixed by it
   exactly when every `θ t` fixes it (`constantAction_isFixed_iff`). So a fixed-point
   representation `c` represents its fixed subgroup functor
   (`constantAction_isRepresentedBy`).
2. **Invariant lifts by averaging** (private lemma `exists_invariant_lift`). Let `Θ` act on a
   formally smooth `R`-algebra `A`, let `|Θ|` be a unit of `R`, and let `I` be a square-zero
   ideal of `B`. A `Θ`-invariant homomorphism `A → B ⧸ I` has a `Θ`-invariant lift
   `A → B`: take any lift `g` and use `x ↦ |Θ|⁻¹ ∑ₜ g(σₜ x)`. The same lemma is private in
   `CyclicFixedSmooth`, so it is restated here with the same proof.
3. **Twisted action** (section `Twisted`). For cocycles `cx`, `cy` of an action `a` over a
   test `T`, `twistedPoint a cx cy b h g = cy(h) · a_h(g) · cx(h)⁻¹`. It is natural in the
   test (`twistedPoint_naturality`), multiplicative in `h` (`twistedPoint_mul`), and compatible
   with restriction (`twistedPoint_restrict`). Its fixed points are the points conjugating `cx`
   to `cy` (`twistedPoint_eq_iff`). These follow the lemmas of the same names in
   `Langlands.GroupScheme.Torus.CocycleConjugacyLifting`, for an arbitrary acting group.
   Cocycles of the constant group are determined by their values at the labels `t`, evaluated
   over the test itself (`cocycle_ext_constant`). The proof cancels the braiding and uses
   `ConstantFinite.component_ext`.
4. **Conjugacy lifting** (section `Coordinates`). Let `C` be a `k`-algebra, `A` the coordinate
   algebra of `H`, and `cx`, `cy` cocycles over `Spec C`. Then `sigma a cx cy t` is the
   endomorphism of `C ⊗ A` that acts on points as the twisted action of the label `t`
   (`coordinatePoint_sigma_comp`). These endomorphisms compose as a right action of `Θ`
   (`sigma_mul`). The point-to-coordinate dictionary is the one of `CocycleConjugacyLifting`
   (`coordinatePoint`, `ofCoordinatePoint`, `structurePoint`). In `exists_conjugate_lift`, a
   point `g₀` over `C ⧸ I` (with `I ^ 2 = ⊥`) conjugating the restricted cocycles is a
   `Θ`-invariant homomorphism `C ⊗ A → C ⧸ I`. Step 2 lifts it to an invariant homomorphism
   `C ⊗ A → C`, that is, to a point over `C` that reduces to `g₀` and conjugates `cx` to `cy`.
   Here `C ⊗ A` is formally smooth over `C` because `H` is smooth.
5. **Smooth action relation** (`cocycleModelActionRelationSmooth`). For an affine finite-type
   cocycle model `M` of the constant action, the action relation `(g, x) ↦ (g · x, x)` is
   smooth. The proof checks the infinitesimal lifting criterion
   `AlgebraicGeometry.AffineLifting.smooth_of_lifting`. A square-zero lifting problem
   amounts to a conjugacy over `C ⧸ I` between the cocycles of two points of `M` over `C`;
   step 4 lifts it. Apart from that step, the argument is the one of
   `Langlands.GroupScheme.Diagonalizable.cocycleModelActionRelationSmooth`.
6. **The affine quotient and conclusion.** The Library theorem
   `AutomorphicAction.AffineFiniteTypeCocycleModelProof.affineFiniteTypeCocycleModel` supplies
   an affine finite-type cocycle model `M`. Given the smooth action relation,
   `SchemeAction.smoothActionAffineOrbit` makes the orbit of the base point of `M` an affine
   open and closed subscheme. Its orbit projection is smooth and surjective.
   `AutomorphicAction.CocycleModel.affineHomogeneousQuotientOfOrbit` turns this orbit into an
   affine homogeneous quotient of `H` by `c`. The Library theorem
   `affineHomogeneousQuotientReductive` then makes `identityComponent C` connected reductive:
   a smooth closed subgroup of a connected reductive group with an affine homogeneous quotient
   has connected reductive identity component.

## Sources

- Gopal Prasad and Jiu-Kang Yu, *On finite group actions on reductive groups and buildings*,
  Invent. Math. 147 (2002), Theorem 2.1. Their proof shows that an orbit is closed, so that
  the homogeneous quotient is affine. The implemented proof reaches the affine quotient through
  cocycle models instead.
- Brian Conrad, Ofer Gabber and Gopal Prasad, *Pseudo-reductive groups*, 2nd edition,
  Propositions A.8.10(2) and A.8.12 (the smooth action relation on a space of cocycles and the
  affine orbit), adapted from groups of multiplicative type to finite constant groups of
  invertible order.
