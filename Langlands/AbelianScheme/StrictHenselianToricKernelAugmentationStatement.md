# The toric part of the fixed Tate module lies in the augmentation submodule

`Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement` is the inclusion
(2.4.6) of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4, part a)
of the proof), stated without the dual abelian variety and pinned to an explicit
specialization map. Vectors of the fixed part of the rational Tate module that specialize
into the Tate module of a split torus of the geometric special fibre lie in the span of the
vectors `(σ - 1) x`. The module states the proposition and does not prove it. It proves
that the proposition gives the same inclusion for a split torus in a relative identity
component of the geometric special fibre,
`StrictHenselianToricKernelAugmentationStatement.identityComponent`.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field (`IsSepClosed (ResidueField W)`), and a fraction field `L` of `W`;
- an abelian scheme `A` over `Spec L`, a Néron model `N : NeronModel W L A`, a natural
  number `ℓ` with `Fact ℓ.Prime`, and `hℓ : IsUnit (ℓ : W)`;
- a natural number `μ` and a homomorphism of commutative group schemes
  `t : GroupScheme.splitTorus.commGroupScheme (Spec k) (ULift (Fin μ)) ⟶ N.geometricSpecialFibre`
  whose underlying morphism of schemes `CommGroupScheme.hom t` is a monomorphism, where `k` is
  `AlgebraicClosure (ResidueField W)` and the source of `t` is the split torus `𝔾_m^μ` over
  `k`;
- an algebraically closed field `Ω` in universe `u`, a geometric point
  `s : Spec Ω ⟶ Spec L`, and invertibility witnesses `hu` for the powers of `ℓ` in
  `Γ(Spec L, ⊤)`;
- a vector `w` of the rational `ℓ`-adic Tate module
  `GroupScheme.Tate.PrimeAdic.Rational T (Over.mk (𝟙 _)) ℓ` of the torus `T = 𝔾_m^μ` at its
  `k`-points.

Write `ρ` for
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`, the action of `FundamentalGroup s (geometricFiberFinite s)` on
`U = Tate.PrimeAdic.Rational A (Over.mk s) ℓ`, and write `V` for its fixed subspace
`Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu`, which is
`⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)` by definition. The specialization of the fixed
part is the linear equivalence

`sp = (N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ) : V ≃ₗ[ℚ_ℓ] V_ℓ(N_k)`,

from `V` to the rational Tate module of the geometric special fibre
`N_k = N.geometricSpecialFibre` at its `k`-points (module
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`). Its first factor
identifies `V` with the rational Tate module of the group `N(W)` of integral points of the
Néron model, through restriction of integral points to the geometric point `s`; its second
factor is the rational Tate map of reduction of integral points to `N_k(k)`.

The conclusion is that the vector `sp⁻¹ (V_ℓ(t) w)` of `U` lies in
`I_U = ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)`, the augmentation submodule spanned by
the vectors `(ρ g - 1) x`. Here `V_ℓ(t)` is
`GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t)`, the
rational Tate map of `t` at `k`-points. Equivalently, `sp⁻¹` maps the image of `V_ℓ(t)` into
`V ∩ I_U`.

## The form for a relative identity component

The theorem `StrictHenselianToricKernelAugmentationStatement.identityComponent` assumes the
proposition and takes the data `W`, `L`, `A`, `N`, `ℓ`, `hℓ`, `Ω`, `s`, `hu` as above. It
also takes a commutative group scheme `J` over `Spec k` with a homomorphism
`i : J ⟶ N.geometricSpecialFibre` satisfying
`GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
(CommGroupScheme.groupHom i)`, and a homomorphism `t` from `𝔾_m^μ` to `J` (instead of
`N_k`) whose underlying morphism of schemes is a monomorphism, and a vector `w` of
`V_ℓ(𝔾_m^μ)`. Its conclusion is that the vector
`(N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).symm (V_ℓ(t) w)` of `U` lies in `I_U`. Here
`N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi : V ≃ₗ[ℚ_ℓ] V_ℓ(J)` is `sp` followed by the
inverse of `N.identityComponentTateEquiv ℓ i hi : V_ℓ(J) ≃ₗ[ℚ_ℓ] V_ℓ(N_k)` (SGA 7 IX 2.2.5,
in the module `Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`).

The proof applies the proposition to `t ≫ i`. The morphism `i` is an open immersion
(`hi.isOpenImmersion`), hence a monomorphism, so the underlying morphism of `t ≫ i`, which
is the composite of those of `t` and `i` (`CommGroupScheme.hom_comp`), is a monomorphism. The
inverse of `N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi` is `sp⁻¹` after
`N.identityComponentTateEquiv ℓ i hi`. The latter is the rational Tate map of
postcomposition with `i` on `k`-points (`NeronModel.identityComponentTateEquiv_apply`), which
is `V_ℓ(i)` (`GroupScheme.Tate.PrimeAdic.rationalMap_eq_rationalPointMap`, in the module
`Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic`). By
`GroupScheme.Tate.PrimeAdic.rationalMap_comp`, `V_ℓ(i) (V_ℓ(t) w) = V_ℓ(t ≫ i) w`. So the
vector is `sp⁻¹ (V_ℓ(t ≫ i) w)`, which lies in `I_U` by the proposition.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`. Over a Henselian trait `S` with residue field `k₀` and for
`ℓ` different from the residue characteristic, write `A^o` for the identity component of the
Néron model, `A_o^o` for its special fibre, `T_o` for the largest subtorus of `A_o^o`
(2.1.1), and `U = T_ℓ(A(K̄))`, `U' = T_ℓ(A'(K̄))` for the dual abelian variety `A'`.

- 2.2.3 and Proposition 2.2.5: the fixed part `U^f`, the `K̄`-points of the finite part of
  the `ℓ`-adic Tate module of `A^o`, is the submodule `U^I` of inertia invariants, and its
  specialization identifies it with `T_ℓ(A_o^o)` ((2.2.3.3), (2.2.3.4)).
- 2.3, (2.3.1)–(2.3.4): the toric part `U^t ⊂ U^f` is the submodule whose special fibre is
  the inclusion `T_ℓ(T_o) ⊂ T_ℓ(A_o^o)` of (2.1.6). In other words, `U^t` is the preimage of
  `T_ℓ(T_o)` under the specialization of the fixed part.
- Théorème 2.4, part a) of the proof: `U^t` is orthogonal to `U'^I` for the canonical
  pairing `φ : U × U' → T_ℓ(K̄^*)` (1.0.3). The proof extends the biextension of
  `(A_K, A'_K)` by `G_m` to `(A^o, A'^o)`, reduces the induced pairing on the fixed parts to
  the special fibre, and concludes by SGA 7 VIII 4.10: the pairing
  `T_ℓ(T_o) × T_ℓ(A'_o^o) → T_ℓ(G_m)` (2.4.5) deduced from a biextension vanishes. This is
  the inclusion (2.4.6), `U^t ⊂ U^f ∩ (U'^f)^⊥`. Remarque 2.6 a) notes that (2.4.6) also
  follows, without biextensions, from an argument with weights of Frobenius after reduction
  to a finite residue field.

The Lean statement follows from these facts in the strictly Henselian case.

- When `W` is strictly Henselian, the finite étale fundamental group of `Spec L` at `s` is
  the absolute Galois group of `L`, which is the inertia group of the source, so `V` is
  `U^I ⊗ ℚ_ℓ`. The equivalence `sp` is the rational form of the specialization of 2.2.5:
  on `ℓ^n`-torsion it sends a fixed point of `A(Ω)` to the reduction of the unique integral
  point of the Néron model restricting to it.
- Since `ℓ` is invertible in `W` and the residue field is separably closed, `W` contains all
  `ℓ`-power roots of unity, the inertia group acts trivially on `T_ℓ(K̄^*)`, and `φ` is
  invariant: `φ(σ x, σ y) = φ(x, y)`. After tensoring with `ℚ_ℓ`, `φ` is perfect. For
  `y ∈ U' ⊗ ℚ_ℓ`, the identity `φ((σ - 1) x, y) = φ(x, σ⁻¹ y - y)` shows that `y` is
  orthogonal to `I_U` exactly when it is invariant. So the orthogonal of `I_U` is
  `U'^I ⊗ ℚ_ℓ`, and by counting dimensions `(U'^I ⊗ ℚ_ℓ)^⊥ = I_U`. Hence (2.4.6) gives
  `U^t ⊗ ℚ_ℓ ⊂ I_U`, that is, `sp⁻¹ (V_ℓ(T_o)) ⊂ I_U`.
- The geometric special fibre `N_k` is the base change of the special fibre to
  `k = AlgebraicClosure (ResidueField W)`, and the largest subtorus of the identity component
  of `N_k` is `T_o ×_{k₀} k` (2.1.1, citing SGA 3 XVII 7.2.1 and XII 1.12). A monomorphism of
  algebraic groups over a field is a closed immersion, so `t` identifies `𝔾_m^μ` with a
  subtorus of `N_k`. Being connected, it lies in the identity component, hence in
  `T_o ×_{k₀} k`, so the image of `V_ℓ(t)` lies in `V_ℓ(T_o ×_{k₀} k)`. Its `ℓ`-power
  torsion points are those of `T_o` because `ℓ`-power torsion of a torus is étale and `k₀`
  is separably closed. The rational Tate module of the identity component of `N_k` maps
  isomorphically onto that of `N_k`, the component group being finite.

The source works with integral Tate modules, the inertia group of a Henselian trait, and the
largest subtorus. The Lean statement uses rational Tate modules, the finite étale
fundamental group at an arbitrary algebraically closed point, the explicit equivalence
`sp`, and any split torus embedded in the geometric special fibre.

Its numerical consequence is the proposition `StrictHenselianToricPartRankStatement`
(module `Langlands.AbelianScheme.StrictHenselianToricPartRankStatement`),
`μ ≤ dim (V ∩ I_U)`: the map `sp⁻¹ ∘ V_ℓ(t)` is injective and `V_ℓ(𝔾_m^μ)` has dimension
`μ`.
