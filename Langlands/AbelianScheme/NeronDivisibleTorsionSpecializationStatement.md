# Torsion of a semiabelian special fibre and the special fibre of an isogeny factor

`Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement`
compares the special fibres of the Néron models of two abelian varieties `A`
and `J` linked by homomorphisms `f : J ⟶ A` and `i : A ⟶ J`, the model of `J`
being taken over a strictly Henselian discrete valuation ring `W'` above the
base `W`. If the `ℓ`-divisible `ℓ`-power torsion of `A` over the fraction
field `L'` of `W'` is rational over the fraction field `L` of `W`, then the
geometric special identity component `G` of the Néron model of `A` has a
homomorphism `ψ` to the semiabelian geometric special identity component `G'`
of the Néron model of `J_{L'}` such that the endomorphism `ε₀` of `G'`
induced by `f ≫ i` maps every point of `ℓ`-power order of `G'` into `ψ(G)`.
The module states the proposition and does not prove it.

## Statement

For every universe `u`, take the following data.

- A discrete valuation ring `W` with fraction field `L`
  (`IsFractionRing W L`), an abelian scheme `A` over `Spec L`, a Néron model
  `N : NeronModel W L A` (from `Langlands/AbelianScheme/NeronModel.lean`), and
  a natural number `ℓ` with `Fact ℓ.Prime` and `IsUnit (ℓ : W)`.
- An abelian scheme `J` over `Spec L` with homomorphisms `f : J ⟶ A` and
  `i : A ⟶ J` (no relation between them is assumed).
- A field `L'` with an `L`-algebra structure, and a discrete valuation ring
  `W'` which is strictly Henselian (`HenselianLocalRing W'` and
  `IsSepClosed (ResidueField W')`), with fraction field `L'`
  (`IsFractionRing W' L'`), with a `W`-algebra structure whose structure map
  is local (`IsLocalHom (algebraMap W W')`), and with a `W`-algebra structure
  on `L'` making `W → W' → L'` and `W → L → L'` equal (`IsScalarTower W W' L'`,
  `IsScalarTower W L L'`).
- The rationality hypothesis, which is the conclusion of
  `UnipotentMonodromyDivisibleTorsionStatement` for `A` and `L'`: for every
  `a : ℕ → (Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X)` (a sequence of
  `L'`-valued points of `A`) and `ν : ℕ` with `a 0 ^ (ℓ ^ ν) = 1` and
  `a (r + 1) ^ ℓ = a r` for all `r`, every `a r` is the restriction
  `Over.homMk (Spec.algebraMap L L') _ ≫ b` of an `L`-valued point
  `b : Over.mk (𝟙 (Spec L)) ⟶ A.toGrp.X`. Points form groups under the group
  law of `A`, written multiplicatively (`open scoped CategoryTheory.MonObj`).
- A Néron model `N'` over `W'` of the base change
  `(baseChange (Spec.algebraMap L L')).obj J`, and an endomorphism
  `ε : N'.group ⟶ N'.group` whose generic fibre is the base change of
  `f ≫ i`: `AbelianScheme.commHom ((baseChange (Spec.algebraMap L L')).map
  (f ≫ i)) ≫ N'.genericIso.hom = N'.genericIso.hom ≫ (CommGroupScheme.baseChange
  (NeronModelInfra.specGenericFibreInclusion W' L')).map ε`. By the Néron
  mapping property such an `ε` exists and is unique
  (`NeronModel.exists_hom_extension`).
- With `k = ResidueField W` and `k̄ = AlgebraicClosure k`, a ring
  homomorphism `τ : ResidueField W' →+* k̄` over `k`:
  `τ.comp (ResidueField.map (algebraMap W W')) = algebraMap k k̄`. It defines
  the geometric point
  `γ = Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W' (ResidueField W')`
  of `Spec W'` over the closed point.
- A commutative group scheme `G'` over `Spec k̄` with a homomorphism
  `j' : G' ⟶ (CommGroupScheme.baseChange γ).obj N'.group` representing the
  relative identity component (`IsRelativeIdentityComponent _
  (CommGroupScheme.groupHom j')`, from
  `Langlands/GroupScheme/RelativeIdentityComponent.lean`), such that
  `Nonempty (SplitSemiabelianPresentation G')` (from
  `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): `G'`
  is an extension of an abelian variety by a split torus.
- An endomorphism `ε₀ : G' ⟶ G'` with
  `ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange γ).map ε`, the restriction of
  the special fibre of `ε` to `G'`.
- A commutative group scheme `G` over `Spec k̄` with a homomorphism
  `j : G ⟶ N.geometricSpecialFibre` with
  `IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
  (CommGroupScheme.groupHom j)`.

The conclusion: there is a homomorphism `ψ : G ⟶ G'` such that for every
`k̄`-point `x : Over.mk (𝟙 (Spec k̄)) ⟶ G'.toGrp.X` and every `m` with
`x ^ (ℓ ^ m) = 1` there is a `k̄`-point `y` of `G` with
`y ≫ (CommGroupScheme.groupHom ψ).hom.hom =
x ≫ (CommGroupScheme.groupHom ε₀).hom.hom`, that is, `ψ(y) = ε₀(x)`.

## Why it holds

The module contains no proof; the following argument (steps 1 and 3 of the
argument on the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`)
shows why the statement holds. Write `k'` for the residue field of `W'`.

1. *The map `ψ`.* The base change `N ×_W W'` is smooth over `W'` with generic
   fibre `A_{L'}`, so the Néron mapping property of `N'` extends `i_{L'}` to a
   homomorphism `N ×_W W' → N'`. Its base change along `γ`, composed with the
   identification of `(N ×_W W') ×_{W'} k̄` with the geometric special fibre of
   `N` (the composite `Spec k̄ → Spec W' → Spec W` is the geometric special
   point of `W`, by the condition on `τ`), maps the connected group `G` into
   the identity component `G'`; this is `ψ`.
2. *Lifting torsion.* Let `x` be a `k̄`-point of `G'` with `ℓ^m x = 0`. As
   `G'` is semiabelian and `ℓ` is invertible in `k̄`, multiplication by `ℓ` is
   surjective on `G'(k̄)`, so there are points `x = x_0, x_1, …` with
   `ℓ x_{r+1} = x_r`. The `ℓ`-power torsion of `N'` is étale over `W'`; as `k'`
   is separably closed, the points `x_r` come from `k'`-points, and as `W'`
   is Henselian they lift uniquely to torsion points `x̃_r` of `N'(W')` of the
   same orders (Bosch, Lütkebohmert and Raynaud, *Néron Models*, §7.3,
   Proposition 3), with `ℓ x̃_{r+1} = x̃_r`.
3. *Rationality.* Through `N'.genericIso`, `N'(W') = J(L')`, and the points
   `a r = f(x̃_r)` of `A(L')` satisfy the hypotheses of the rationality
   assumption with `ν = m`; so `a r` is the restriction of a point `b_r` of
   `A(L) = N(W)`. As restriction to `L'` is injective, `ℓ^m b_0 = 0` and
   `ℓ b_{r+1} = b_r`.
4. *Reduction.* The component group of the geometric special fibre of `N` is
   finite. The class of `b_0` in it is killed by a power of `ℓ` and is
   divisible by every power of `ℓ` (`b_0 = ℓ^r b_r`), so it is trivial: the
   reduction `y` of `b_0` lies in `G`. Then `ψ(y)` is the reduction of
   `i(b_0) = i(f(x̃_0)) = ε(x̃_0)`, which is `ε₀(x)`.

## Sources

The statement is a derived one: it isolates steps 1 and 3 of the argument on
the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`
(`Langlands/AbelianScheme/StrictHenselianIsogenyFactorFiniteKernelStatement.md`),
which follows Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990):

- §7.3, Lemma 2 and Proposition 3 (printed p. 179): for `l` prime to the
  residue characteristic, the kernel of multiplication by `l` on a smooth
  commutative group scheme of finite type is étale, and over a strictly
  Henselian discrete valuation ring reduction is bijective on its points;
- §7.4, Proposition 3 and its proof (printed pp. 182–183), where torsion
  points of the special fibre of a semiabelian model are compared through
  their lifts.

The rationality hypothesis is the conclusion of
`UnipotentMonodromyDivisibleTorsionStatement`
(`Langlands/AbelianScheme/UnipotentMonodromyDivisibleTorsionStatement.lean`),
which states it for finite separable `L'/L` when the monodromy on the
rational `ℓ`-adic Tate module of `A` is unipotent.
