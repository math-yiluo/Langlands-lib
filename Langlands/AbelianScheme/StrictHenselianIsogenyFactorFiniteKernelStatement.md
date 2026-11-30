# A finite-kernel map from the special identity component of an isogeny factor

`Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelStatement`
says the following. Let `A` be an abelian variety over the fraction field `L`
of a strictly Henselian discrete valuation ring `W`, on whose rational
`ℓ`-adic Tate module the inertia group acts unipotently, and let `A` be an
isogeny factor of an abelian variety `J`. If `J` acquires semiabelian
reduction over a finite separable extension of `L`, then the identity
component of the geometric special fibre of the Néron model of `A` maps
with finite kernel to an extension of an abelian variety by a split torus.
The module states the proposition and does not prove it.

## Statement

The hypotheses are word for word those of
`StrictHenselianUnipotentInertiaIsogenyFactorStatement`
(`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaIsogenyFactorStatement.lean`),
whose page explains them:

- a strictly Henselian discrete valuation ring `W` (`HenselianLocalRing W`,
  `IsSepClosed (ResidueField W)`) with fraction field `L`, an abelian
  scheme `A` over `Spec L`, a Néron model `N : NeronModel W L A`, and a
  prime `ℓ` with `IsUnit (ℓ : W)`;
- for every algebraically closed field `Ω` in universe `u`, every
  geometric point `s : Spec Ω ⟶ Spec L`, every family `hu` of invertibility
  witnesses for the powers of `ℓ` and every `g` in
  `FundamentalGroup s (geometricFiberFinite s)`, the endomorphism
  `(ρ g).toLinearMap - 1` of the rational `ℓ`-adic Tate module of `A` is
  nilpotent, where `ρ` is
  `Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu`;
- an abelian scheme `J` over `Spec L`, homomorphisms `f : J ⟶ A` and
  `i : A ⟶ J`, and `n > 0` with `i ≫ f = n • 𝟙 A` (so `f ∘ i` is
  multiplication by `n` on `A`);
- a finite separable field extension `L'` of `L`, a discrete valuation ring
  `W'` with fraction field `L'` and a local homomorphism `W → W'`, the maps
  `W → W' → L'` and `W → L → L'` being equal;
- a Néron model `N'` over `W'` of the base change
  `(baseChange (Spec.algebraMap L L')).obj J`, with
  `N'.HasGeometricSemiabelianReduction`.

Let `k̄ = AlgebraicClosure (ResidueField W)`. The conclusion is: for every
commutative group scheme `G` over `Spec k̄` and every homomorphism
`j : G ⟶ N.geometricSpecialFibre` that represents the relative identity
component of the geometric special fibre (`IsRelativeIdentityComponent
N.geometricSpecialFibre.toGrp (CommGroupScheme.groupHom j)`, from
`Langlands/GroupScheme/RelativeIdentityComponent.lean`), there are a
commutative group scheme `G'` over `Spec k̄` with a split semiabelian
presentation (`Nonempty (SplitSemiabelianPresentation G')`, from
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`) and a
homomorphism `φ : G ⟶ G'` whose scheme-theoretic kernel is finite over `k̄`
(`IsFinite (CommGroupScheme.kernel φ).X.hom`).

The group `G` is the identity component of the special fibre of `N` over
`k̄`; the predicate `IsRelativeIdentityComponent` determines it up to
isomorphism. The group `G'` is, in the argument below, the identity
component of the special fibre of `N'`, transported to `k̄`.

## The argument

The following argument, from the page of
`StrictHenselianUnipotentInertiaIsogenyFactorStatement`, shows why the
statement holds; the module does not contain it. Write `d = dim A`,
`g = dim J`, `k` and `k'` for the residue fields of `W` and `W'`, and `G'`
for the identity component of the special fibre of `N'` over an algebraic
closure of `k'`. Since `k'/k` is algebraic (step 0), that closure is an
algebraic closure of `k`, isomorphic to `k̄` over `k`, and `G'` is
transported along such an isomorphism,
as in `SplitSemiabelianPresentation.baseChange`
(`Langlands/AbelianScheme/GeometricSemiabelianReductionDescent.lean`).

0. `W'` is the integral closure of `W` in `L'`: that closure is local
   because `W` is Henselian, a discrete valuation ring because `L'/L` is
   finite separable, and a discrete valuation ring of `L'` containing it
   equals it. So `W'` is Henselian and `k'/k` is purely inseparable; in
   particular `k'` is separably closed.
1. *The maps.* `N ×_W W'` is smooth over `W'` with generic fibre `A_{L'}`,
   so the Néron mapping property of `N'` extends `i_{L'}` to a homomorphism
   `N ×_W W' → N'`, which induces `ψ : G → G'`. Put `E = i ∘ f` and
   `E' = n - E` in `End(J)`; then `E + E' = n` and `f ∘ E' = 0`, and both
   extend to `N'` and act on `G'`.
2. *`dim E(G') ≥ d`.* Multiplication by `n` is surjective on `G'`, so
   `G' = E(G') + E'(G')`. The schematic closure `Z` in `N'` of `ker f_{L'}`,
   of dimension `g - d`, is flat over `W'`, so its special fibre has
   dimension at most `g - d`; `E'` maps the identity component of `N'`
   into `Z`. Hence `dim E'(G') ≤ g - d`.
3. *Torsion.* Let `x` be a point of `G'` with `ℓ^ν x = 0`, and choose
   `x = x_0, x_1, …` in `G'` with `ℓ x_{r+1} = x_r`, so that
   `ℓ^{ν+r} x_r = 0`. These points are `k'`-rational and lift uniquely to
   torsion points `x̃_r` of `N'(W') = J(L')` of the same orders, with
   `ℓ x̃_{r+1} = x̃_r` (Bosch, Lütkebohmert and Raynaud, *Néron Models*,
   §7.3, Proposition 3). Place `f(x̃_r)`, a point of `A[ℓ^{ν+r}]`, at
   level `ν + r`, and fill the levels below `ν` with `ℓ^{ν-s} f(x̃_0)` at
   level `s`. This is an element `t` of the integral Tate module `T_ℓ(A)`
   fixed by the open subgroup of inertia attached to `L'`. Every element
   `g` of inertia has a power `g^m`, `m > 0`, in that subgroup; as
   `ρ g - 1` is nilpotent on `V_ℓ(A)` and `m` is invertible in `ℚ_ℓ`, one
   has `(ρ g)^m - 1 = (ρ g - 1) u` with `u` invertible (the Library lemma
   `isUnit_geom_sum_of_isNilpotent_sub_one`), so `ρ g` fixes the image of
   `t` in `V_ℓ(A)`. The map `T_ℓ(A) → V_ℓ(A)` is injective and
   equivariant, so `g` fixes `t` and each of its coordinates. Hence every
   `f(x̃_r)` lies in `A(L) = N(W)`. As the component group of the special
   fibre of `N` is finite, `f(x̃_0) = ℓ^r f(x̃_r)` reduces to a point `y`
   of `G` for large `r`, and `ψ(y) = E(x)`.
4. *Finite kernel.* The points of `ℓ`-power order are dense in the
   semiabelian group `G'` and `ψ(G)` is closed, so `E(G') ⊆ ψ(G)` and
   `dim ψ(G) ≥ d = dim G`. Hence `ker ψ` has dimension zero; it is of finite
   type over `k̄`, hence finite.

## Relation to the sources

The statement is a derived one: it is steps 0 to 4 of the argument for
`StrictHenselianUnipotentInertiaIsogenyFactorStatement`, which follows the
methods of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990):

- §7.3, Proposition 3 (printed p. 179): over a strictly Henselian discrete
  valuation ring, reduction is bijective on `l`-torsion of a smooth
  commutative group scheme of finite type, `l` prime to the residue
  characteristic;
- §7.3, Corollary 7 (printed pp. 180–181) and §7.4, Lemma 2 (printed
  p. 182): semiabelian reduction is invariant under isogeny and passes to
  factors of exact sequences;
- §7.4, Proposition 3 and its proof (printed pp. 182–183): the torsion
  points of order prime to the residue characteristic are dense in every
  connected subgroup of a semiabelian special fibre, and a homomorphism
  injective on them has finite kernel.

The descent of the action of inertia replaces the passage through
Grothendieck's criterion of echelon two in SGA 7 I, Exposé IX,
Corollaire 3.8, (vi) ⇒ (i). Together with
`FiniteKernelSplitSemiabelianStatement`, the statement implies
`StrictHenselianUnipotentInertiaIsogenyFactorStatement`; the module
`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaIsogenyFactorReduction.lean`
proves that implication.
