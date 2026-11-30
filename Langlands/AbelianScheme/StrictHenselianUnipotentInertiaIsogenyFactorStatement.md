# Descent of semiabelian reduction to an isogeny factor with unipotent inertia

`Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorStatement`
says the following. Let `A` be an abelian variety over the fraction field `L`
of a strictly Henselian discrete valuation ring `W`, on whose rational
`ℓ`-adic Tate module the inertia group acts unipotently, and let `A` be an
isogeny factor of an abelian variety `J`. If `J` acquires semiabelian
reduction over a finite separable extension of `L`, then `A` has semiabelian
reduction over `W` itself. The module states the proposition and does not
prove it.

## Statement

The universe is `u`. The data on `A` are those of
`StrictHenselianUnipotentInertiaSemiabelianStatement`:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with
  separably closed residue field (`IsSepClosed (ResidueField W)`), that is,
  a strictly Henselian discrete valuation ring;
- a fraction field `L` of `W` (`IsFractionRing W L`);
- an abelian scheme `A` over `Spec L`, that is, an abelian variety over
  `L`;
- a Néron model `N : NeronModel W L A` (from
  `Langlands/AbelianScheme/NeronModel.lean`);
- a natural number `ℓ` with `Fact ℓ.Prime` and `IsUnit (ℓ : W)`, so that
  `ℓ` differs from the residue characteristic of `W`.

The hypothesis on `A` is also the one of that statement. For every
algebraically closed field `Ω` in universe `u`, every geometric point
`s : Spec Ω ⟶ Spec L`, every family `hu` of invertibility witnesses for the
powers of `ℓ` in `Γ(Spec L, ⊤)`, and every `g` in
`FundamentalGroup s (geometricFiberFinite s)`, the endomorphism

`(ρ g).toLinearMap - 1`

of the rational `ℓ`-adic Tate module `V_ℓ(A)` is nilpotent, where `ρ` is
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu` from
`Langlands/AbelianScheme/Tate/PrimeMonodromy.lean`.

The further data are:

- an abelian scheme `J` over `Spec L` with homomorphisms `f : J ⟶ A` and
  `i : A ⟶ J`, and a natural number `n > 0`, such that
  `i ≫ f = n • 𝟙 A`. The composition is in diagrammatic order: `f ∘ i` is
  multiplication by `n` on `A`. In particular `f` is surjective and `i`
  has finite kernel, so `A` is an isogeny factor of `J`;
- a field `L'` with an `L`-algebra structure that is finite
  (`Module.Finite L L'`) and separable (`Algebra.IsSeparable L L'`);
- a discrete valuation ring `W'` with a `W`-algebra structure whose
  structure map is a local homomorphism (`IsLocalHom (algebraMap W W')`),
  with fraction field `L'` (`IsFractionRing W' L'`), the maps
  `W → W' → L'` and `W → L → L'` being equal (the two `IsScalarTower`
  instances over the `W`-algebra `L'`). These are the instances asked of a
  discrete valuation ring in `JacobianPotentialSemiabelianStatement`;
- a Néron model `N'` over `W'` of the base change
  `(baseChange (Spec.algebraMap L L')).obj J` of `J` to `L'`.

If `N'.HasGeometricSemiabelianReduction`, then
`N.HasGeometricSemiabelianReduction`. This is the predicate of
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`: the
identity component of the geometric special fibre, over the algebraic
closure of the residue field, is an extension of an abelian variety by a
split torus, the torus being the scheme-theoretic kernel of a smooth
surjective homomorphism onto the abelian variety.

## The argument

The statement is a derived one. It isolates what remains of the Galois
criterion of semistable reduction (SGA 7 I, Exposé IX, Corollaire 3.8,
(vi) ⇒ (i)) once a Jacobian with potentially semiabelian reduction and
surjecting onto `A` has been chosen. The following argument, which uses the
methods of Bosch, Lütkebohmert and Raynaud, *Néron Models*, §7.3 and §7.4,
shows why it holds. It needs neither the duality of abelian varieties nor
Grothendieck's orthogonality theorem.

Write `d = dim A` and `g = dim J`, let `k` and `k'` be the residue fields of
`W` and `W'`, and let `k̄` be an algebraic closure of `k'`. The ring `W'` is
the integral closure of `W` in `L'`. Indeed that closure is a local ring
because `W` is Henselian, and it is a discrete valuation ring because
`L'` is finite separable over `L`. A discrete valuation ring of `L'`
containing `W` contains that closure, and a discrete valuation ring is a
maximal proper subring of its fraction field, so the two are equal. Hence
`W'` is Henselian, and `k'` is a purely inseparable extension of `k`, so it
is separably closed. Let `G` and `G'` be the identity components of the
special fibres of `N` and `N'` over `k̄`. Then `G` has dimension `d`, and
`G'` is semiabelian of dimension `g`.

*The maps.* The scheme `N ×_W W'` is smooth over `W'` with generic fibre
`A_{L'}`. By the Néron mapping property of `N'`, the homomorphism `i_{L'}`
extends to a homomorphism `N ×_W W' → N'`; let `ψ : G → G'` be the map it
induces. Put `E = i ∘ f` and `E' = n - E` in `End(J)`. Then `E + E' = n`
and `f ∘ E' = n f - (f ∘ i) ∘ f = 0`. Both endomorphisms extend to `N'`
and act on `G'`.

*A lower bound for `dim E(G')`.* Multiplication by `n` is surjective on the
semiabelian group `G'`, so `G' = E(G') + E'(G')`. The kernel of `f_{L'}`
has dimension `g - d`, since `f` is surjective. Its schematic closure `Z`
in `N'` is flat over `W'`, so its special fibre has dimension at most
`g - d`. The identity component of `N'` is flat over `W'`, and `E'` maps
its generic fibre into `ker f_{L'}`, so `E'` maps it into `Z`. Hence
`dim E'(G') ≤ g - d` and `dim E(G') ≥ d`.

*Torsion points.* Let `x` be a point of `G'` of order `ℓ^ν`. Since `G'` is
semiabelian, `x` is the first term of a sequence `x = x_0, x_1, …` in `G'`
with `ℓ x_{r+1} = x_r`. These points are rational over `k'`, because the
`ℓ`-power torsion of the special fibre of `N'` is étale over the separably
closed field `k'`. As `W'` is Henselian and `ℓ` is invertible, they lift
uniquely to torsion points `x̃_r` of `N'(W') = J(L')` of the same orders
(*Néron Models*, §7.3, Proposition 3), and `ℓ x̃_{r+1} = x̃_r`. The points
`f(x̃_r)` of `A(L')` then form, after a shift of the index by `ν`, an
element `t` of the Tate module `T_ℓ(A)` fixed by the open subgroup `I'` of
the inertia group `I` that corresponds to `L'`. Every `g` in `I` has a
power `g^m` in `I'` with `m > 0`. As `ρ g - 1` is nilpotent and `m` is
invertible in `ℚ_ℓ`, one has `(ρ g)^m - 1 = (ρ g - 1) u` with `u`
invertible and commuting with `ρ g`, so `ρ g` fixes the image of `t` in
`V_ℓ(A)`. The Tate module of `A` is torsion-free, so `I` fixes `t`, hence
each `f(x̃_r)`, and these are points of `A(L) = N(W)`. Their reductions are `ℓ`-power torsion points
of the special fibre of `N`. The component group of that fibre is finite,
so `f(x̃_0) = ℓ^r f(x̃_r)` reduces into the identity component for large
`r`. The reduction `y` of `f(x̃_0)` is thus a point of `G`, and
`ψ(y)` is the reduction of `i(f(x̃_0)) = E(x̃_0)`, which is `E(x)`.

*Conclusion.* The points of `ℓ`-power order are dense in the semiabelian
group `G'`, and `ψ(G)` is a closed subgroup of `G'`, so
`E(G') ⊆ ψ(G)`. Hence `dim ψ(G) ≥ d = dim G`, and `ψ` has finite kernel.
By Chevalley's theorem `G` is an extension of an abelian variety by a
smooth connected affine group `H`, the product of a torus and a unipotent
group. The image of `H` in `G'` lies in the torus of `G'`, because a
homomorphism from a connected affine group to the abelian quotient of `G'`
is trivial. A homomorphism from a unipotent
group to a torus is trivial, so the unipotent part of `H` lies in the
finite kernel of `ψ`; being connected, it is trivial. So `H` is a torus,
which splits over the algebraically closed field `k̄`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990):

- §7.3, Proposition 3 (printed p. 179): for a smooth commutative group
  scheme `G` of finite type over a discrete valuation ring `R` and an
  integer `l` prime to the residue characteristic, the reduction map from
  the `l`-torsion of `G(R^sh)` to the `l`-torsion of `G(k_s)` is bijective.
- §7.3, Lemma 5, Proposition 6 and Corollary 7 (printed pp. 180–181): an
  isogeny of abelian varieties extends to the Néron models, and one of them
  is semiabelian if and only if the other is.
- §7.4, Lemma 2 (printed p. 182): for an exact sequence
  `0 → A' → A → A'' → 0` of abelian varieties over `K`, the middle term has
  semiabelian reduction if and only if both outer terms have. The proof
  uses Poincaré's complete reducibility theorem and §7.3, Corollary 7.
  Over the extension `L'` this gives semiabelian reduction of `A_{L'}`
  from that of `J_{L'}`; the pair `(f, i)` with `f ∘ i = n` plays the role
  of the complement.
- §7.4, Proposition 3 (printed pp. 182–183): a smooth separated model with
  semiabelian reduction of an abelian variety is an open subgroup scheme of
  the Néron model. The proof is the model for the argument above: torsion
  points of order prime to the residue characteristic are dense in every
  connected subgroup of a semiabelian group over a separably closed field,
  and a homomorphism injective on them has finite kernel.
- §7.4, Theorem 6 (printed p. 184), stated there without proof and with a
  reference to SGA 7 IX 3.5: the Galois criterion of semiabelian reduction.

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX
(Lecture Notes in Mathematics 288, 1972), in the registered transcription:

- Corollaire 3.8: the equivalent conditions of Proposition 3.5, among them
  (i) semistable reduction, are equivalent to (vi) the inertia group `I`
  acts unipotently on `T_ℓ(A(K̄))`. The proof of (vi) ⇒ (i) passes to a
  subgroup of finite index of `I`, over which the action has echelon two
  (Corollaire 3.7), and uses that a unipotent action of `I` on a vector
  space of characteristic zero has the echelon of its restriction to a
  subgroup of finite index.
- Théorème 3.6 and its proof: `A` acquires semistable reduction over the
  normalization of the trait in a finite separable extension.

The statement differs from these sources as follows.

- By Corollaire 3.8 the conclusion follows from the hypothesis on `A`
  alone, so the proposition is a consequence of
  `StrictHenselianUnipotentInertiaSemiabelianStatement`. The additional
  data `J`, `f`, `i`, `L'`, `W'` and `N'` are the inputs of the argument
  above, which replaces the passage through echelon two and the criterion
  3.5 by the comparison map `ψ`.
- When `W` is strictly Henselian, the finite étale fundamental group of
  `Spec L` at a geometric point is the absolute Galois group of `L`, which
  is the inertia group of the sources. The hypothesis is asked at every
  geometric point; the actions at two geometric points are conjugate.
- The hypothesis is on `V_ℓ(A) = T_ℓ(A) ⊗ ℚ_ℓ`. The Tate module is a free
  `ℤ_ℓ`-module of finite rank, so unipotence on `V_ℓ(A)` and on `T_ℓ(A)`
  are equivalent.
- The conclusion is the geometric form of semiabelian reduction. Since the
  residue field of `W` is separably closed, a torus over it is already
  split, and the identity component of the special fibre stays an
  extension of an abelian variety by a torus over the algebraic closure.
