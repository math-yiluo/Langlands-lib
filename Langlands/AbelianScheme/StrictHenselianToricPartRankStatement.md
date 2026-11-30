# The toric part in the orthogonality theorem, in rank form, over a strictly Henselian trait

`Langlands.AbelianScheme.StrictHenselianToricPartRankStatement` is the numerical content of
the easy half of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4,
part a) of the proof, inclusion (2.4.6)), stated without the dual abelian variety. If a split
torus of rank `μ` embeds in the geometric special fibre of the Néron model, then the
inertia-fixed vectors of the rational Tate module that also lie in the span of the vectors
`(σ - 1) x` form a space of dimension at least `μ`. The module states the proposition and
does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field (`IsSepClosed (ResidueField W)`), and a fraction field `L` of `W`;
- an abelian scheme `A` over `Spec L`, a Néron model `N : NeronModel W L A`, and a natural
  number `ℓ` with `Fact ℓ.Prime` and `IsUnit (ℓ : W)`;
- a natural number `μ` and a homomorphism of commutative group schemes
  `t : GroupScheme.splitTorus.commGroupScheme (Spec k) (ULift (Fin μ)) ⟶ N.geometricSpecialFibre`
  whose underlying morphism of schemes `CommGroupScheme.hom t` is a monomorphism, where `k` is
  `AlgebraicClosure (ResidueField W)` and the source of `t` is the split torus `𝔾_m^μ` over
  `k`;
- an algebraically closed field `Ω` in universe `u`, a geometric point
  `s : Spec Ω ⟶ Spec L`, and invertibility witnesses `hu` for the powers of `ℓ` in
  `Γ(Spec L, ⊤)`.

Write `ρ` for
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`, the action of `FundamentalGroup s (geometricFiberFinite s)` on
`U = Tate.PrimeAdic.Rational A (Over.mk s) ℓ`, and put

- `V = ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)`, the fixed part of `U`;
- `I_U = ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)`, the augmentation submodule spanned
  by the vectors `(ρ g - 1) x`.

The conclusion is the inequality `μ ≤ Module.finrank ℚ_ℓ (V ⊓ I_U)`.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, section 2. Over a Henselian
trait `S` with residue field `k` and for `ℓ` different from the residue characteristic,
write `U = T_ℓ(A(K̄))`, `U' = T_ℓ(A'(K̄))` for the dual abelian variety `A'`, `T_o` for the
largest subtorus of the identity component `A_o^o` of the special fibre and
`μ = dim T_o` (2.1.1), (2.1.9).

- 2.3, (2.3.2)–(2.3.4): the toric part `U^t ⊂ U^f ⊂ U` is the submodule whose special fibre
  is the inclusion `T_ℓ(T_o) ⊂ T_ℓ(A_o^o)` of (2.1.6); its rank is `rank T_ℓ(T_o) = μ`
  (2.1.11, and the diagram (2.5.4)). By Proposition 2.2.5 the fixed part `U^f` is the
  submodule `U^I` of inertia invariants.
- Théorème 2.4, part a) of the proof: the toric part `U^t` is orthogonal to the fixed part
  `U'^I` of the dual under the canonical pairing `φ : U × U' → T_ℓ(K̄^*)` (1.0.3), which
  gives the inclusion (2.4.6), `U^t ⊂ U^I ∩ (U'^I)^⊥`. Part b) proves that (2.4.6) is an
  equality; only the inclusion is used here.

The Lean statement follows from these facts in the strictly Henselian case. In this
paragraph `r` stands for the rank of the torus in the Lean statement (the Lean variable `μ`),
and `μ` keeps the meaning `dim T_o` of the source.

- When `W` is strictly Henselian, the finite étale fundamental group of `Spec L` at `s` is
  the absolute Galois group of `L`, which is the inertia group `I` of the source. Since `ℓ`
  is invertible in `W` and the residue field is separably closed, `W` contains all
  `ℓ`-power roots of unity, so `I` acts trivially on `T_ℓ(K̄^*)` and the pairing `φ` is
  `I`-invariant: `φ(σ x, σ y) = φ(x, y)`.
- After tensoring with `ℚ_ℓ`, `φ` is a perfect pairing. For `y ∈ U' ⊗ ℚ_ℓ`, the identity
  `φ((σ - 1) x, y) = φ(x, σ⁻¹ y - y)` shows that `y` is orthogonal to `I_U` exactly when
  `σ⁻¹ y = y` for all `σ ∈ I`. So the orthogonal of `I_U` is `U'^I ⊗ ℚ_ℓ`, and by counting
  dimensions `(U'^I ⊗ ℚ_ℓ)^⊥ = I_U`. The inclusion (2.4.6) becomes
  `U^t ⊗ ℚ_ℓ ⊂ V ∩ I_U`, whence `μ = dim (U^t ⊗ ℚ_ℓ) ≤ dim (V ∩ I_U)`.
- The geometric special fibre `N.geometricSpecialFibre` is the base change of the special
  fibre, a smooth group scheme of finite type, to `k = AlgebraicClosure (ResidueField W)`.
  The formation of the largest subtorus commutes with extension of the base field (2.1.1,
  citing SGA 3 XVII 7.2.1 and XII 1.12), so the largest subtorus of the identity component
  of the geometric special fibre has dimension `μ`. A monomorphism of algebraic groups over
  a field is a closed immersion, so `t` identifies `𝔾_m^r` with a subtorus of the geometric
  special fibre. Being connected, this subtorus lies in the identity component, hence in its
  largest subtorus, and `r ≤ μ ≤ dim (V ∩ I_U)`.

The source works with the integral Tate modules and the inertia group of a Henselian trait.
The Lean statement uses the rational Tate module, the finite étale fundamental group at an
arbitrary geometric point, and any split torus embedded in the geometric special fibre.

The numerical form of part b) of Théorème 2.4, the bound `dim (V ∩ I_U) ≤ dim V - 2 a` for
the abelian rank `a` of the special fibre, is the proposition
`StrictHenselianOrthogonalityRankStatement` of
`Langlands/AbelianScheme/StrictHenselianOrthogonalityRankStatement.lean`.
