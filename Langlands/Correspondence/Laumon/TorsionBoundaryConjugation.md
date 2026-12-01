# Conjugating the local Galois modules of an étale sheaf on a curve

Let `C` be an integral scheme with function field `K(C)`, `Ω = K(C)^sep` (`SeparableClosure`),
`U ⊆ C` a nonempty open and `F` an étale sheaf of `Λ`-modules on `U`, for a field `Λ`. At a
place `Q`, a prime of the integral closure of `Γ(C, W)` in `Ω` for a nonempty open `W`, the
decomposition field `K_Q = placeDecompositionField C W Q` is the fixed field of the stabilizer
of `Q`, and [`EulerPoincare`](EulerPoincare.md) defines the local Galois module
`torsionBoundaryModule Λ F Q`: the fibre, as an abelian group, of the pullback of `F` along the
punctured henselian neighbourhood `henselianPoint C U W Q : Spec K_Q → U` at the Galois point
`Spec Ω → Spec K_Q`, with its action of `Gal(Ω / K_Q)`. The torsion Swan conductor
`torsionCompletionSwan Λ F D` of a completion datum `D` at `Q` is the real number

`∫ v in Set.Ioi 0, Real.logb (Nat.card Λ) (Nat.card M / Nat.card M^{D.φ(G^v)})`,

where `M` is this module, `G^v` is the upper ramification group of `κ((t))`, `κ = D.κ`, and the
integral is the Bochner integral for Lebesgue measure. The conventions of these Lean functions
matter because the statements below hold for every field `Λ` and every sheaf `F`: `Nat.card` of
an infinite type is `0`, `Real.logb` is `0` when its base or argument is `0`, so the integrand is
`0` when `Λ` or `M` is infinite; and the Bochner integral of a function that is not integrable
is `0`. When `Λ` and `M` are finite the integrand is `dim_Λ (M / M^{G^v})`; if moreover the
characteristic of `Λ` differs from that of `κ` (for instance for a finite locally constant sheaf
`F` of `Λ`-modules), the value is the Swan conductor of Raynaud 1965, §1, p. 130 and §2,
p. 131, as explained for `TorsionCompletionSwanIndependenceStatement` in
[`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md).

This module shows that conjugation by an element `τ ∈ Gal(Ω / K(C))` identifies the local
Galois modules at any two places `Q` and `Q'`, compatibly with the Galois actions conjugated by
`τ`, and that the torsion Swan conductor is therefore unchanged when the map `φ` to the
decomposition group is conjugated by `τ`. The mathematics is the standard fact that all these
fibres are the stalk of `F` at one geometric generic point, on which `Gal(Ω / K(C))` acts.
Together with `PlaceCompletionDatum.transport` and `PointCompletionChoice.exists_conj` this
proves `TorsionCompletionSwanTransportStatement` (in
[`TorsionCompletionSwanTransportProof`](TorsionCompletionSwanTransportProof.md)).

## Definitions

- `AlgebraicGeometry.Scheme.pointSmallEtalePrecompHom a h`: for geometric points
  `s, s' : Spec Ω → S` of a scheme `S` (with `Ω` separably closed) and an endomorphism `a` of
  `Spec Ω` with `h : a ≫ s = s'`, the morphism of points of the small étale site
  `pointSmallEtale s' ⟶ pointSmallEtale s` sending a lift `x : Spec Ω → V` of `s` (for `V` étale
  over `S`) to the lift `a ≫ x` of `s'`. Through Mathlib's
  `GrothendieckTopology.Point.Hom.presheafFiber` it gives maps of stalks
  `F_s → F_{s'}` sending the germ of a section `t` at `x` to its germ at `a ≫ x`.
  (weil-conjectures' `Scheme.pointSmallEtaleHom`, in `ConstructibleSheaf.LowerStarSpecialization`,
  is the case `s = s'` and `a = Spec σ` for a ring endomorphism `σ` of `Ω`.)
- `galoisFiberUpperStarIso Λ Ω h F`: for a field `L`, a separably closed extension `Ω` of `L`,
  `h : Spec L → X` and an étale sheaf `F` of `Λ`-modules on `X`, the isomorphism of abelian
  groups between the fibre of `h^* F` at the Galois point `galoisPoint L Ω` and the stalk of `F`
  at `Spec Ω → Spec L → X`. It composes the comparison of fibres with the forgetful functor,
  the universe lift of fibres, and the stalk of a pullback (`Etale.upperStarCompSheafFiberIso`
  from weil-conjectures).
- `galoisFiberConj Λ a ha F`: for fields `L`, `L'` with algebras to `Ω`, `h : Spec L → X`,
  `h' : Spec L' → X`, and an automorphism `a` of `Spec Ω` with
  `ha : a ≫ (Spec Ω → Spec L → X) = (Spec Ω → Spec L' → X)`, the additive isomorphism from the
  Galois fibre of `h^* F` to that of `h'^* F` obtained by identifying both with stalks of `F`
  and applying the map of stalks given by `a`; the inverse uses `a⁻¹`.
- `specGaloisIso C τ`: for `τ ∈ Gal(Ω / K(C))`, the automorphism `Spec τ` of `Spec Ω`.
- `torsionBoundaryConj Q Q' τ F`: the additive isomorphism
  `torsionBoundaryModule Λ F Q ≃+ torsionBoundaryModule Λ F Q'` given by `galoisFiberConj` for
  `a = Spec τ`.
- `torsionBoundarySwan Λ Q F κ φ`: for a finite field `κ` and any map
  `φ : Gal(κ((t))^sep / κ((t))) → Gal(Ω / K_Q)`, the real number
  `∫ v in Set.Ioi 0, Real.logb (Nat.card Λ) (Nat.card M / Nat.card {m ∈ M : φ(g) m = m for all g ∈ G^v})`
  with `M = torsionBoundaryModule Λ F Q`, with the conventions above (integrand `0` when `Λ` or
  `M` is infinite, integral `0` when the integrand is not integrable). For `κ = D.κ` and
  `φ = D.φ` of a completion datum `D` it is `torsionCompletionSwan Λ F D`. For an arbitrary `φ`
  it is only this formal expression: for instance, if `φ` is constant at an element acting
  without nonzero fixed vectors on a finite `M ≠ 0`, the integrand is a positive constant on
  `(0, ∞)`, the integral diverges and the Lean value is `0`. The module uses it only to state
  the conjugation invariance pointwise in `φ`.

## Statements

Point maps:

- `pointSmallEtalePrecompHom_hom_app_left`: the lift attached to `x` is `a ≫ x`.
- `toPresheafFiber_pointSmallEtalePrecompHom` and `presheafFiber_pointSmallEtalePrecompHom_apply` (for
  presheaves of modules): the map of stalks sends the germ of `t` at `x` to the germ of `t` at
  `a ≫ x`.
- `presheafFiber_pointSmallEtalePrecompHom_comp_apply`: the map given by `a` followed by the map given
  by `b` is the map given by `c` whenever `b ≫ a = c`.
- `presheafFiber_pointSmallEtalePrecompHom_id_apply`: the map given by the identity of `Spec Ω` is the
  identity.

Galois fibres, for `h : Spec L → X`:

- `toPresheafFiber_galoisFiberUpperStarIso_inv` and its elementwise form
  `galoisFiberUpperStarIso_inv_toPresheafFiber`: the inverse of `galoisFiberUpperStarIso` sends
  the germ of `t ∈ F(V)` at a point `v` of `V` over `Spec Ω → Spec L → X` to the germ of the
  image of `t` under the unit of `h^* ⊣ h_*` at the point of `V ×_X Spec L` given by `v` and
  `Spec Ω → Spec L` (`pointSmallEtaleFiberEtaleIso`).
- `galoisOverHom_left_comp`: for `σ ∈ Gal(Ω / L)`, `Spec σ` fixes the geometric point
  `Spec Ω → Spec L → X`.
- `pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom`: the point of `V ×_X Spec L` attached to
  `Spec σ ≫ v` is the point attached to `v` precomposed with `Spec σ`.
- `galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom`: under `galoisFiberUpperStarIso`,
  the action of `σ ∈ Gal(Ω / L)` on the Galois fibre of `h^* F` is the map of stalks of `F`
  given by `Spec σ`.
- `galoisFiberConj_presheafFiberAct`: if `σ ∈ Gal(Ω / L)` and `σ' ∈ Gal(Ω / L')` satisfy
  `a ≫ Spec σ = Spec σ' ≫ a`, then `galoisFiberConj a` carries the action of `σ` to the action
  of `σ'`.

Places of `C`:

- `specAlgebraMap_henselianPoint`: `Spec Ω → Spec K_Q → U` equals
  `curveGeometricGenericPoint U`.
- `specGaloisIso_hom_curveGeometricGenericPoint`: `Spec τ` followed by the geometric generic
  point is the geometric generic point, since `τ` fixes `K(C)`.
- `specGaloisIso_hom_henselianPoint`: hence `Spec τ` carries the geometric point over `K_Q` to
  the one over `K_Q'`, the hypothesis `ha` of `galoisFiberConj`.
- `torsionBoundaryConj_ρ`: if `σ ∈ Gal(Ω / K_Q)` and `σ' ∈ Gal(Ω / K_Q')` satisfy
  `σ'(τ x) = τ(σ x)` for all `x ∈ Ω`, then `torsionBoundaryConj Q Q' τ F` carries the action
  of `σ` on the local Galois module at `Q` to the action of `σ'` on the one at `Q'`.
- `torsionCompletionSwan_eq_torsionBoundarySwan`: `torsionCompletionSwan Λ F D` is
  `torsionBoundarySwan Λ Q F D.κ D.φ` (by definition).
- `torsionBoundarySwan_conj`: if `φ : Gal(κ((t))^sep / κ((t))) → Gal(Ω / K_Q)` and
  `φ' : Gal(κ((t))^sep / κ((t))) → Gal(Ω / K_Q')` satisfy `φ'(g)(τ x) = τ(φ(g)(x))` for all `g`
  and `x`, then `torsionBoundarySwan Λ Q' F κ φ' = torsionBoundarySwan Λ Q F κ φ`. No
  hypothesis on `τ` relates `Q` and `Q'`; the condition on `φ` and `φ'` carries it.

## Proofs

- The point-map lemmas are computed on germs: `pointSmallEtalePrecompHom` acts on lifts by
  precomposition, and Mathlib's `Point.Hom.presheafFiber` sends germs along the map of fibres.
  Elementwise statements use `toPresheafFiber_jointly_surjective`, which needs the forgetful
  functor of `ModuleCat` to preserve filtered colimits of the universe of the site
  (`preservesFilteredColimitsOfSize_shrink`).
- The germ formula for `galoisFiberUpperStarIso` unfolds its three factors and uses the germ
  formulas of each: `toPresheafFiber_presheafFiberCompIso_hom_app` (Mathlib),
  `toPresheafFiber_uliftSheafFiberIso_hom_app` and
  `unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom` (weil-conjectures).
- `galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom` is checked on a germ `[V, v, t]`:
  both sides are the germ of the image of `t` under the unit at the point attached to
  `Spec σ ≫ v`, which is `galoisOverHom σ` followed by the point attached to `v`
  (`pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom`, by the universal property of the
  pullback), and that is how `σ` acts on the Galois fibre
  (`toPresheafFiber_presheafFiberAct_apply`).
- `galoisFiberConj` is an additive bijection because the maps of stalks given by `a` and `a⁻¹`
  compose to the map given by the identity. `galoisFiberConj_presheafFiberAct` rewrites both
  actions as maps of stalks by the previous lemma and compares the composites `a ≫ Spec σ` and
  `Spec σ' ≫ a` with `presheafFiber_pointSmallEtalePrecompHom_comp_apply`.
- `specAlgebraMap_henselianPoint` holds since `K(C) → K_Q → Ω` is the inclusion `K(C) → Ω`;
  `torsionBoundaryConj_ρ` is `galoisFiberConj_presheafFiberAct` with `Spec τ ≫ Spec σ` and
  `Spec σ' ≫ Spec τ` the spectra of `τ ∘ σ = σ' ∘ τ`.
- `torsionBoundarySwan_conj`: `torsionBoundaryConj Q Q' τ F` is a bijection of the modules, and
  for each `v` it restricts to a bijection between the vectors fixed by `φ(G^v)` and those fixed
  by `φ'(G^v)`, since by `torsionBoundaryConj_ρ` it carries `φ(g) m` to `φ'(g)` applied to the
  image of `m`. So the integrands agree at every `v`.
