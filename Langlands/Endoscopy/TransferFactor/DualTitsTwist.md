# The Galois twist of the dual Tits representatives

Module `Langlands.Endoscopy.TransferFactor.DualTitsTwist`, namespace
`Langlands.Endoscopy.TransferFactor.DualTits`. It builds on
`Langlands.Endoscopy.TransferFactor.DualTitsCocycle`.

## Setting

As there, `grp ⊆ GL_n(ℂ) × W` is a matrix model of an L-group and `P : RootPairing ι ℤ X Y` a
finite reduced root pairing with base `b`. In addition `Γ` is a group acting on `Y` by
`ρY : Representation ℤ Γ Y`, `q : W →* Γ`, and `δ : Γ →* RootPairing.Aut P`.

`TwistData grp P b ρY δ q j x s` bundles:

- `splitting`: `IsDualSplitting grp P b j x s` (a pinned splitting with section `s`);
- `lifts`: `SimpleLifts grp b j x` (unique simple Tits elements satisfying the braid
  relations);
- `delta`: the coweight map of `δ σ` is `ρY σ⁻¹`, i.e. `δ` lifts the action of `Γ` on `T̂`
  (`σ t = t ∘ ρY(σ⁻¹)`) to automorphisms of the root pairing;
- `stable`: for every `w` there is `ω ∈ P.weylGroup` with
  `s(w) j(t) s(w)⁻¹ = j(ω⁻¹ (q(w) t))` for all `t`.

## Results

For `H : TwistData grp P b ρY δ q j x s`:

- `H.omega w` is the Weyl element of `stable`, and it is unique (`eq_omega`).
  `H.aut w = ω_w⁻¹ δ(q(w))` is the automorphism of `P` through which `s(w)` acts on `T̂`
  (`conj_section`). It permutes the simple roots and the simple root homomorphisms
  (`conj_root`, `aut_mem_support`), hence preserves positivity (`isPos_aut_iff`).
- `H.lift w = n(ω_w)` (`tits H.lifts (H.omega w)`) satisfies
  `IsGaloisWeylTwist grp P b ρY q j x s w (H.omega w) (H.lift w)` (`isGaloisWeylTwist`);
  conversely every `(ω, m)` with this property is `(ω_w, n(ω_w))`
  (`eq_of_isGaloisWeylTwist`). Hence `existsUnique_isGaloisWeylTwist`: there is exactly one
  function `a : W → GL_n(ℂ)` such that every `a(w)` is the Tits representative of a Weyl
  element `ω` with `Int(a(w) s(w)) = q(w)` on `T̂`.
- `lift_eq_of`: `a(w)` depends only on `s(w)` and `q(w)`; `lift_mem`: `(a(w), 1) ∈ grp`.
- `omega_mul`: `ω_{uv} = ω_u · g_u ω_v g_u⁻¹` with `g_u = H.aut u`; `section_tits`:
  `s(u) n(ω) s(u)⁻¹ = n(g_u ω g_u⁻¹)`.
- `lift_mul_lift` (LS §2.6 with Lemma 2.1.A):
  `(a(u) s(u)) (a(v) s(v)) = j(titsSign b ω_u (g_u ω_v g_u⁻¹)) · a(uv) s(uv)`.
- `titsSign_eq`: this defect is the product of `(-1) ⊗ α_β` over the roots `β > 0` with
  `δ(q(u))⁻¹ β < 0` and `δ(q(u) q(v))⁻¹ β > 0`; in Lean, `δ(σ)⁻¹ β` is
  `(δ σ⁻¹).indexEquiv β`.

## Provenance

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6: the
section `w ↦ n(ω_T(σ)) s(w)` over the relative Weyl element `ω_T(σ)`, and its multiplication
computed with Lemma 2.1.A. The formulation with a lift `δ` of the Galois action to
automorphisms of the root pairing is internal: it is the form in which the Galois action on the
root datum of a maximal torus is available, through
`Langlands.GroupScheme.IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus`.

## Proof as implemented

1. **The automorphism `g_w`.** `conj_section` rewrites `stable` with `delta` as
   `Int(s(w)) = autDual P (ω_w⁻¹ δ(q(w)))`. Uniqueness of `ω_w` and the identification in
   `eq_of_isGaloisWeylTwist` use that automorphisms of `P` are determined by their action on
   `T̂` (`autDual_injective`) together with injectivity of `j`: for
   `IsGaloisWeylTwist … w ω m`, first `m = n(ω)` (`eq_tits`), then
   `Int(n(ω) s(w)) = q(w)` gives `ω · g_w = δ(q(w))`, so `ω = ω_w`.
2. **Simple roots.** `IsDualSplitting.section_root` gives a simple `a'` with
   `s(w) x_a s(w)⁻¹ = x_{a'}`, and `eq_indexEquiv_of_conj` shows `a' = g_w a`. Positivity is
   then preserved by `Langlands.Group.RootBase.isPos_indexEquiv_iff`.
3. **Cocycle of `ω`.** Since `s` is multiplicative, `Int(s(uv)) = Int(s(u)) Int(s(v))`, so
   `g_{uv} = g_u g_v`, which rewrites as
   `(ω_u g_u ω_v g_u⁻¹)⁻¹ δ(q(uv))` (`aut_mul`); uniqueness of `ω_{uv}` gives `omega_mul`.
4. **Product.** `(a(u) s(u)) (a(v) s(v)) = n(ω_u) (s(u) n(ω_v) s(u)⁻¹) s(u) s(v)`, and
   `section_tits` (from `tits_conj_aut`) turns the middle factor into `n(g_u ω_v g_u⁻¹)`. Then
   `tits_mul_tits` and `omega_mul` give `lift_mul_lift`.
5. **Signs.** In `titsSign b v v'` with `v = ω_u` and `v v' = ω_{uv}`, one has
   `v⁻¹ = g_u δ(q(u))⁻¹` and `(v v')⁻¹ = g_u g_v δ(q(u) q(v))⁻¹`; since `g_u` and `g_v`
   preserve positivity, the conditions `v⁻¹ β < 0` and `(v v')⁻¹ β > 0` become
   `δ(q(u))⁻¹ β < 0` and `δ(q(u) q(v))⁻¹ β > 0`.
