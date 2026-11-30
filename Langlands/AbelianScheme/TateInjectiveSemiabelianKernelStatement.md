# Abelian quotients detected through a Tate-injective map to a semiabelian group

`Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement` states that, over an
algebraically closed field, a homomorphism `ψ : G → G'` from a smooth connected commutative
algebraic group to a semiabelian variety that is injective on rational `ℓ`-adic Tate modules
detects the abelian quotients of `G`: a Tate vector of `G` that `ψ` sends into the toric part
of `G'` is killed by every homomorphism from `G` to an abelian variety. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- an algebraically closed field `k` and a prime `ℓ` with `(ℓ : k) ≠ 0`;
- commutative group schemes `G` and `G'` over `Spec k`, where the structure morphism of `G` is
  smooth and quasi-compact and the underlying scheme of `G` is connected
  (`ConnectedSpace G.X.left`);
- a split semiabelian presentation `P' : SplitSemiabelianPresentation G'`
  (`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): an abelian scheme
  `P'.quotient` over `Spec k` and a smooth surjective homomorphism
  `P'.quotientMap : G' ⟶ P'.quotient.toCommGroupScheme` whose kernel is isomorphic to a split
  torus;
- a homomorphism `ψ : G ⟶ G'` of commutative group schemes.

Write `V_ℓ(H)` for `GroupScheme.Tate.PrimeAdic.Rational H.toGrp (Over.mk (𝟙 _)) ℓ`, the
rational `ℓ`-adic Tate module `ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓ(H)` formed from the `k`-points of `H`
(`Langlands/AbelianScheme/Tate/PrimeAdic.lean`), and `V_ℓ(f)` for the `ℚ_ℓ`-linear map
`GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom f)`
induced by a homomorphism `f`.

The hypothesis is that `V_ℓ(ψ) : V_ℓ(G) → V_ℓ(G')` is injective. The conclusion is: for every
abelian scheme `B` over `Spec k`, every homomorphism `q : G ⟶ B.toCommGroupScheme` and every
`x ∈ V_ℓ(G)`, if `V_ℓ(ψ ≫ P'.quotientMap) x = 0` then `V_ℓ(q) x = 0`. In other words
`ker V_ℓ(ψ ≫ P'.quotientMap) ⊆ ker V_ℓ(q)`.

## Role

This is the structural input for the behaviour of Grothendieck's orthogonality theorem
(A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, Théorème 2.4) under a
finite separable extension of the base field. For an abelian variety with Néron model `N` over
a strictly Henselian discrete valuation ring and a finite separable extension of the fraction
field over which the abelian variety has semiabelian reduction with Néron model `N'`, the
Néron mapping property gives a homomorphism `ψ` from the identity component of the geometric
special fibre of `N` to that of `N'`. Through the specialization isomorphisms
(SGA 7 IX, (2.2.3.3) and Proposition 2.2.5) the map `V_ℓ(ψ)` is the inclusion of the inertia invariants of the
`ℓ`-adic Tate module into the invariants of the smaller inertia group, hence injective. The
statement then transfers the orthogonality theorem from `N'`, where the special fibre is
semiabelian, back to `N`.

## Mathematical content

The following argument proves the statement; none of it is formalized in this module.

1. *Chevalley decomposition.* By Chevalley's theorem for commutative groups
   (`CommutativeChevalleyStatement`; Bosch, Lütkebohmert and Raynaud, *Néron Models*,
   Springer, 1990, §9.2, Theorem 1) there is a smooth surjective homomorphism `π : G → A` onto
   an abelian variety whose kernel `L` is smooth, connected and affine. Over the algebraically
   closed field `k`, `L` is the product of a torus `T_L` of some dimension `μ_L` and a unipotent
   group `U_L`. Every homomorphism from `L` to an abelian variety is zero: its schematic image
   is affine (a quotient of the affine algebraic group `L`), proper (a closed subgroup of the
   abelian variety), connected (the image of the connected `L`) and reduced (the image of the
   smooth, hence reduced, `L`), so it is a finite, reduced, connected group scheme over the
   algebraically closed field `k`, that is, the trivial group. (Smoothness of `L` matters here:
   the kernel of the relative Frobenius of an elliptic curve is a connected affine group with a
   nonzero homomorphism to the curve.) Hence `q` and `P'.quotientMap ∘ ψ` vanish on `L` and
   factor through the quotient `π`: `q = β ∘ π` and `P'.quotientMap ∘ ψ = β' ∘ π` for
   homomorphisms `β : A → B` and `β' : A → P'.quotient`.
2. *Tate modules of `G`.* The Tate module sequence of SGA 7 IX, (2.1.8), applied to
   `0 → L → G → A → 0`, gives `0 → V_ℓ(L) → V_ℓ(G) → V_ℓ(A) → 0`. Left exactness holds
   because `L(k)` is a subgroup of `G(k)`. For right exactness, an `ℓ^n`-torsion point `a` of
   `A(k)` has a preimage `g ∈ G(k)` because `π` is surjective on `k`-points, and `ℓ^n g` lies in
   `L(k)`, which is `ℓ`-divisible; subtracting an `ℓ^n`-th root of `ℓ^n g` in `L(k)` gives an
   `ℓ^n`-torsion lift. The `ℓ^n`-torsion lifts of `a` form a coset of the finite group
   `L(k)[ℓ^n]`, and an inverse limit of nonempty finite sets is nonempty, so a compatible
   sequence in `A(k)` lifts to a compatible sequence in `G(k)`. The
   kernel `V_ℓ(L) = V_ℓ(T_L)` has dimension `μ_L` (the unipotent part has no `ℓ`-power torsion),
   so `dim V_ℓ(G) = μ_L + 2 dim A`. The same argument applies to every smooth connected subgroup
   `G_1` of `G` that is an `L`-torsor over a smooth connected subgroup `K` of `A`: then
   `dim V_ℓ(G_1) = μ_L + 2 dim K`.
3. *`V_ℓ(β')` is injective.* The scheme-theoretic kernel of `β'` may be nonreduced (for example
   when `β'` is a relative Frobenius), so let `K` be the identity component of its reduction
   (`reducedKernelIdentityComponent` in `Langlands/AbelianScheme/ChevalleyKernelIdentityComponent.lean`).
   Over the algebraically closed field `k`, `K` is a smooth, proper, connected subgroup of `A`,
   that is, an abelian subvariety, and `K(k)` is a subgroup of finite index in the kernel
   `(ker β')(k)` of `β'` on `k`-points. If `(x_n)` is a compatible sequence of `ℓ^n`-torsion
   points of `(ker β')(k)`, then the class of `x_n` in the finite quotient
   `F = (ker β')(k) / K(k)` is `ℓ`-power torsion and lies in `ℓ^j F` for every `j` (because
   `x_n = ℓ^j x_{n+j}`), hence is zero. So every `x_n` lies in `K(k)` and
   `ker V_ℓ(β') = V_ℓ(K)`. Let `G_1 = π⁻¹(K)`. It is an `L`-torsor over `K`, hence smooth and
   connected, and `dim V_ℓ(G_1) = μ_L + 2 dim K` by step 2. Since `β'` vanishes on `K`, the
   composite `P'.quotientMap ∘ ψ` vanishes on `G_1`, so `ψ` maps `G_1` into the torus
   `T' = ker P'.quotientMap`. The composite of `ψ|_{G_1}` with the quotient
   `T' → T' / ψ(L)` factors through `G_1 / L = K`, and a homomorphism from an abelian variety to
   an affine group is zero, so `ψ(G_1) = ψ(L)`. Moreover `ψ(L) = ψ(T_L)` because `U_L` has no
   nonzero homomorphism to a torus. So `V_ℓ(ψ)` maps `V_ℓ(G_1)` (a subspace of `V_ℓ(G)`) into
   the Tate module of the torus `ψ(T_L)`, which has dimension at most `μ_L`. Injectivity of
   `V_ℓ(ψ)` forces `2 dim K ≤ 0`, so `K = 0`, `V_ℓ(K) = 0` and `V_ℓ(β')` is injective.
4. *Conclusion.* If `V_ℓ(P'.quotientMap ∘ ψ) x = V_ℓ(β')(V_ℓ(π) x) = 0`, then `V_ℓ(π) x = 0`
   by step 3, so `V_ℓ(q) x = V_ℓ(β)(V_ℓ(π) x) = 0`.

The dimension count `dim V_ℓ = μ + 2α` for a smooth connected commutative group with toric
rank `μ` and abelian rank `α` is SGA 7 IX, (2.1.8)–(2.1.11).
