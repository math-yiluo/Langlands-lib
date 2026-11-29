# Bases of relative one-forms transported along squares of schemes

This module compares the section-level transport `formTransport` of relative one-forms
(module `RelativeFormTransport`) with the algebraic Kähler map of the rings of sections on affine
charts. It uses the comparison to carry bases of relative one-forms along pullback squares and
along formally étale maps, and it proves a Jacobian criterion for formal étaleness on affine
charts. It contains no `sorry` and no new axioms.

## Mathematical content

Let `g : X ⟶ Y`, `b : T ⟶ S`, `fX : X ⟶ T` and `fY : Y ⟶ S` form a commutative square
`g ≫ fY = fX ≫ b`. Let `US ⊆ S`, `UT ⊆ T`, `W ⊆ Y` and `V ⊆ X` be affine opens lying over each
other. Then `Γ(Y, W)` is a `Γ(S, US)`-algebra and `Γ(X, V)` is a `Γ(T, UT)`-algebra, and
`relativeDifferentialsSectionsIso` identifies the sections of `Ω_{Y/S}` on `W` with
`Ω[Γ(Y, W)/Γ(S, US)]`, and likewise for `X`. Under these identifications, transport along the
square is the Kähler map `KaehlerDifferential.map` of the square of section rings. This holds
because both maps are semilinear and send `d a` to `d (g^* a)`, and the differentials `d a` span
the sections on an affine chart.

Three consequences follow.

* **Pushouts and pullbacks.** If the square of section rings is a pushout, the Kähler map is a
  base change (Mathlib's `KaehlerDifferential.tensorKaehlerEquiv`), so transport sends a basis on
  `W` to a basis on `V`. For a pullback square of schemes and `V = g⁻¹ W ∩ fX⁻¹ UT`, the section
  rings form a pushout (Mathlib's `isIso_pushoutSection_of_isAffineOpen`).
* **Formally étale maps over a fixed base.** If `T = S`, `b = 𝟙` and `Γ(Y, W) → Γ(X, V)` is
  formally étale, then `Ω[Γ(X, V)/Γ(T, UT)]` is the base change of `Ω[Γ(Y, W)/Γ(T, UT)]`
  (Mathlib's `KaehlerDifferential.isBaseChange_of_formallyEtale`), so transport sends bases to
  bases.
* **Jacobian criterion.** Over a fixed base, if `Γ(X, V)` is formally smooth over `Γ(T, UT)` and
  transport sends a basis on `W` to a basis on `V`, then `Γ(Y, W) → Γ(X, V)` is formally étale.
  This is the affine form of the criterion that a morphism of smooth schemes inducing an
  isomorphism on relative differentials is étale (Bosch, Lütkebohmert and Raynaud, *Néron
  Models*, 1990, §2.2, Corollary 10).

## Declarations

Namespace `Langlands.Scheme`.

- `span_range_relativeDifferentialsDerivation`: on an affine chart `W` over an affine open of the
  base, the differentials of sections span `Γ(Ω_{Y/S}, W)`.
- `relativeDifferentials_semilinearMap_ext`: two semilinear maps out of `Γ(Ω_{Y/S}, W)` that
  agree on differentials of sections are equal.
- `appLE_eq_of_eq`: equal morphisms have equal section maps between two opens.
- `appLE_comp_appLE_of_comm`: the square of section rings of a commutative square of schemes
  commutes.
- `relativeDifferentialsSectionsIso_formTransport`: on affine charts, transport along a
  commutative square is the Kähler map of the section rings, after the identifications
  `relativeDifferentialsSectionsIso`.
- `isBaseChange_map_of_isPushout`: for a pushout square of rings `R → S`, `R → A`, `A → B`,
  `S → B`, the Kähler map `Ω[A/R] → Ω[B/S]` is a base change along `A → B`.
- `pushoutTransportBasis w hUS hUT hW hV hP η`: if the square of section rings is a pushout
  (`hP`), the basis of `Γ(Ω_{X/T}, V)` obtained from a basis `η` of `Γ(Ω_{Y/S}, W)`;
  `pushoutTransportBasis_apply`: its members are the transports `formTransport g b w h (η i)`.
- `isAffineOpen_of_isPullback`, `isPushout_appLE_of_isPullback`: for a pullback square of schemes
  and `V = g⁻¹ W ⊓ fX⁻¹ UT`, the open `V` is affine and the section rings form a pushout.
- `pullbackTransportBasis H hTS hWS hVeq hUS hUT hW η` and `pullbackTransportBasis_apply`: the
  transported basis for a pullback square `H`.
- `appLE_comp_appLE_of_comm_id`, `relativeDifferentialsSectionsIso_formTransport_id`: the
  versions over a fixed base `T` (square `g ≫ fY = fX ≫ 𝟙 T`), with the section rings as
  `Γ(T, UT)`-algebras.
- `etaleTransportBasis g w hWT hVT h hUT hW hV hE η` and `etaleTransportBasis_apply`: the
  transported basis when `(g.appLE W V h).hom` is formally étale (`hE`).
- `formallyEtale_of_formTransport_basis`: the Jacobian criterion. If
  `(fX.appLE UT V hVT).hom` is formally smooth and the bases `η` of `Γ(Ω_{Y/T}, W)` and `ψ` of
  `Γ(Ω_{X/T}, V)` satisfy `ψ i = formTransport g (𝟙 T) w h (η i)`, then
  `(g.appLE W V h).hom` is formally étale.

## Proofs

`span_range_relativeDifferentialsDerivation` transports `KaehlerDifferential.span_range_derivation`
along the inverse of `relativeDifferentialsSectionsIso`, using
`relativeDifferentialsSectionsIso_inv_D`. The extensionality lemma is
`LinearMap.ext_on_range` applied to this spanning statement.

`relativeDifferentialsSectionsIso_formTransport` (and its `_id` version) composes transport with
the section isomorphisms to obtain two semilinear maps `Γ(Ω_{Y/S}, W) → Ω[Γ(X, V)/Γ(T, UT)]`.
Both send `d a` to `d (g.appLE W V h a)`: on the transport side by `formTransport_D` and
`relativeDifferentialsSectionsIso_D`, on the Kähler side by `KaehlerDifferential.map_D`. They are
equal by the extensionality lemma.

`isBaseChange_map_of_isPushout` is `IsBaseChange.of_equiv` applied to
`KaehlerDifferential.tensorKaehlerEquiv`, after checking on pure tensors that the equivalence
restricts to the Kähler map. `pushoutTransportBasis` is `IsBaseChange.basis` of this base change
applied to `η` moved to `Ω[Γ(Y, W)/Γ(S, US)]`, moved back along the section isomorphism of `X`.
The `_apply` lemma follows from `IsBaseChange.basis_apply` and the comparison theorem.
`isAffineOpen_of_isPullback` uses `Scheme.Hom.isPullback_resLE` (the restricted square is a
pullback of affine schemes). `isPushout_appLE_of_isPullback` is
`isIso_pushoutSection_iff` together with `isIso_pushoutSection_of_isAffineOpen`.
`etaleTransportBasis` is the same construction with
`KaehlerDifferential.isBaseChange_of_formallyEtale`.

`formallyEtale_of_formTransport_basis` applies the Library lemma
`SmoothRelationGoodPoint.formallyEtale_of_bijective_mapBaseChange`. A formally smooth algebra
over `Γ(T, UT)` is formally étale over `Γ(Y, W)` once
`KaehlerDifferential.mapBaseChange : Γ(X, V) ⊗ Ω[Γ(Y, W)] → Ω[Γ(X, V)]` is bijective. By the
comparison theorem, this map sends the base-changed basis `1 ⊗ η i` to `ψ i`. So it is the linear
equivalence between the two bases (`Basis.equiv`), hence bijective.
