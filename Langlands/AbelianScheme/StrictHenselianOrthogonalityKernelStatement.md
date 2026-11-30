# Inertia-invariant augmentation vectors specialize into every abelian kernel

The module defines the predicate `Langlands.AbelianScheme.NeronModel.OrthogonalityKernel` on
a Néron model and the proposition
`Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement`, which asserts the
predicate for every Néron model over a strictly Henselian discrete valuation ring. Together
they are a form of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4)
that involves neither the dual abelian variety nor the Weil pairing. It says that the vectors
of the rational `ℓ`-adic Tate module that are fixed by inertia and lie in its augmentation
submodule specialize, under the explicit isomorphism `NeronModel.inertiaInvariantTateEquiv`,
into the kernel of the Tate map of every homomorphism from the special identity component to
an abelian variety. The module states the proposition and does not prove it.

## Statement

`StrictHenselianOrthogonalityKernelStatement` quantifies, at universe `u`, over a strictly
Henselian discrete valuation ring `W` (`IsDiscreteValuationRing`, `HenselianLocalRing`,
separably closed residue field) with fraction field `L`, an abelian scheme `A` over `Spec L`
and a Néron model `N : NeronModel W L A`, and asserts `N.OrthogonalityKernel`.

The predicate `N.OrthogonalityKernel` quantifies over:

- a prime `ℓ` with `hℓ : IsUnit (ℓ : W)`;
- a commutative group scheme `J` over `Spec k`, where `k` is `AlgebraicClosure (ResidueField W)`,
  with a homomorphism `i : J ⟶ N.geometricSpecialFibre` such that
  `CommGroupScheme.groupHom i` is a relative identity component
  (`GroupScheme.IsRelativeIdentityComponent`) of the geometric special fibre of `N`;
- an abelian scheme `B` over `Spec k` and an arbitrary homomorphism
  `q : J ⟶ B.toCommGroupScheme`; no hypothesis is imposed on `q`;
- an algebraically closed field `Ω` with a morphism `s : Spec Ω ⟶ Spec L`, and the
  invertibility `hu` of the powers of `ℓ` on `Spec L`;
- a vector `v` of `V = Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu`, the subspace of the rational `ℓ`-adic Tate module
  `Tate.PrimeAdic.Rational A (Over.mk s) ℓ` fixed by every element `g` of the finite étale
  fundamental group `FundamentalGroup s (geometricFiberFinite s)`, acting through
  `Tate.PrimeAdic.rationalMonodromyRepresentation`.

Write `I` for the augmentation submodule `⨆ g, LinearMap.range (ρ g - 1)`, the span of the
vectors `ρ g x - x`. The conclusion is: if `v` lies in `I`, then

`GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
  (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) = 0`.

Here `N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi : V ≃ₗ[ℚ_ℓ] V_ℓ(J)` is the specialization
isomorphism defined in `Langlands/AbelianScheme/StrictHenselianInertiaInvariantTateProof.lean`
(SGA 7 I, IX 2.2.5): a fixed vector comes from the Tate module of the integral points of the
Néron model, which is reduced to the geometric special fibre and then identified with the
Tate module of its identity component `J`. Both Tate modules on the right are formed from
points over `Spec k` itself.

The `ℓ`-adic Tate modules here are rational, so the statement is the vanishing of a
`ℚ_ℓ`-linear map on the subspace `V ∩ I` of `V`.

## Mathematical content

Over a strictly Henselian base the finite étale fundamental group of `Spec L` at `s` is the
inertia group, so `V` is the inertia-fixed part `V_ℓ(A)^I`. Grothendieck's orthogonality
theorem, SGA 7 I, Exposé IX, Théorème 2.4 (in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`), says that the toric part `V^t` of the Tate module, the
preimage under specialization of the Tate module of the largest torus `T_o` of `J`, is the
intersection of the fixed part `V` with the orthogonal of the fixed part `V'^I` of the Tate
module of the dual abelian variety `A'` under the Weil pairing `φ`:

`V^t = V ∩ (V'^I)^⊥`.

Part a) of the proof is the inclusion `⊆` (by VIII 4.10); part b) is the equality, which
amounts to the left nondegeneracy of the biextension of the special identity components
(VIII 4.11, via a result of Raynaud's thesis, IX 1.5).

The Weil pairing is compatible with the Galois action, `φ(g x, g y) = φ(x, y)`, so for
`y ∈ V'^I` one has `φ(g x - x, y) = φ(g x, g y) - φ(x, y) = 0`. Hence `I ⊆ (V'^I)^⊥` and

`V ∩ I ⊆ V ∩ (V'^I)^⊥ = V^t`.

Finally, the specialization of `V^t` is `V_ℓ(T_o) ⊆ V_ℓ(J)`, and every homomorphism from the
torus `T_o` to the abelian variety `B` is zero: its image is a closed subgroup scheme that is
both affine (as the image of the affine group `T_o`) and proper (as a closed subscheme of `B`),
and connected and reduced (as the image of the smooth connected group `T_o`), hence trivial. So `q` kills `T_o`, the rational Tate map of `q`
kills `V_ℓ(T_o)`, and it therefore kills the specialization of `V ∩ I`. This is the
proposition.

Conversely, applied to a Chevalley quotient `q : J → B_o` whose kernel is a smooth connected
affine group, the proposition gives back the inclusion `V ∩ I ⊆ V^t`. Indeed that kernel is an
extension of a unipotent group by `T_o`, so it has the same rational Tate module as `T_o`, and
by left exactness of Tate modules the kernel of the Tate map of `q` is `V_ℓ(T_o)`. Over the
strictly Henselian base the inertia group acts trivially on the `ℓ`-power roots of unity, and
the Weil pairing is nondegenerate, so the orthogonal of `I` in `V_ℓ(A')` is `V'^I` and
`I = (V'^I)^⊥`. The inclusion `V ∩ I ⊆ V^t` is therefore the inclusion
`V ∩ (V'^I)^⊥ ⊆ V^t` of Théorème 2.4, written without duality. Together with the
surjectivity of the Tate map of a Chevalley quotient, it yields the rank inequality
`2 a + dim (V ∩ I) ≤ dim V` of `StrictHenselianOrthogonalityRankStatement`.
