import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial

/-!
# Irreducible subquotients of complex `(𝔤, K)`-modules

Let `(ρ, π)` be an admissible `(𝔤𝔩_n(ℂ), U(n))`-module (`IsComplexGKModule`,
`IsAdmissibleGKModule`) and let `W < N` be stable subspaces. This file constructs an irreducible
admissible subquotient `Q` of `N / W` with two properties
(`exists_irreducible_subquotient_lift`):

* scalar actions descend from `V` to `Q`: an element `u` of `U(𝔤)` that acts on `V` by a
  scalar `c` acts on `Q` by `c`;
* compact intertwiners into `Q` lift: every nonzero `U(n)`-intertwiner from a matrix
  representation `τ` into `Q` gives a `U(n)`-intertwiner `T` from `τ` into `V` with all values
  in `N` and some value outside `W`.

The second point uses that `U(n)` is compact: `U(n)`-intertwiners lift along equivariant
surjections out of a module whose vectors are `U(n)`-finite with continuous matrix coefficients
(`IsComplexGKModule.exists_lift_gkIntertwiner`, from
`exists_lift_intertwiner_of_compact_mul_scalar`).

See `ComplexGKSubquotient.md`.
-/

noncomputable section

open Module
open scoped Matrix TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Automorphic

universe uV uW

section Complex

variable {n : ℕ}

local notation "K" => Matrix.unitaryGroup (Fin n) ℂ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ

/-- **Lifting `U(n)`-intertwiners.** If `q` is a `U(n)`-equivariant surjection out of a complex
`(𝔤, K)`-module, every `U(n)`-intertwiner from a matrix representation `τ` into the target of
`q` is `q` composed with a `U(n)`-intertwiner from `τ` into the source. -/
theorem IsComplexGKModule.exists_lift_gkIntertwiner {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsComplexGKModule n ρ π)
    (σ : Representation ℂ K W) (q : V →ₗ[ℂ] W) (hqs : Function.Surjective q)
    (hq : ∀ k x, q (ρ k x) = σ k (q x)) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
    {ψ : (Fin d → ℂ) →ₗ[ℂ] W} (hψ : ψ ∈ gkIntertwiners σ d τ) :
    ∃ T ∈ gkIntertwiners ρ d τ, q ∘ₗ T = ψ := by
  obtain ⟨T, hT, hqT⟩ := exists_lift_intertwiner_of_compact_mul_scalar (MonoidHom.id K)
    continuous_id ρ σ
    (fun x => ⟨FiniteVectors.orbitSpan ρ x, h.1 x, FiniteVectors.self_mem_orbitSpan ρ x,
      fun k y hy => (FiniteVectors.orbitSubrepresentation ρ x).apply_mem_toSubmodule k hy⟩)
    (fun μ x => h.2.1 x μ) (fun k => ⟨k, 1, fun x => by simp⟩) q hqs hq τ ψ hψ
  exact ⟨T, hT, hqT⟩

/-- **An irreducible subquotient of a strict inclusion.** Let `(ρ, π)` be an admissible complex
`(𝔤, K)`-module and `W < N` stable subspaces. There is an irreducible admissible complex
`(𝔤, K)`-module `(ρQ, πQ)` (a subquotient of `N / W`) such that every element of `U(𝔤)`
acting on `V` by a scalar acts on it by the same scalar, and every nonzero `U(n)`-intertwiner
`ψ` from a matrix representation `τ` into it yields a `U(n)`-intertwiner `T` from `τ` into `V`
with values in `N` and some value outside `W`. -/
theorem exists_irreducible_subquotient_lift {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (hgk : IsComplexGKModule n ρ π)
    (hadm : IsAdmissibleGKModule ρ) {W N : Submodule ℂ V} (hW : IsGKSubmodule ρ π W)
    (hN : IsGKSubmodule ρ π N) (hWN : W < N) :
    ∃ (Q : Type uV) (_ : AddCommGroup Q) (_ : Module ℂ Q) (ρQ : Representation ℂ K Q)
      (πQ : L →ₗ⁅ℂ⁆ Module.End ℂ Q),
      IsComplexGKModule n ρQ πQ ∧ IsIrreducibleGKModule ρQ πQ ∧ IsAdmissibleGKModule ρQ ∧
      (∀ (u : UniversalEnvelopingAlgebra ℂ L) (c : ℂ),
        (∀ v, envelopingAction π u v = c • v) → ∀ q, envelopingAction πQ u q = c • q) ∧
      ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (ψ : (Fin d → ℂ) →ₗ[ℂ] Q),
        ψ ∈ gkIntertwiners ρQ d τ → ψ ≠ 0 →
          ∃ T ∈ gkIntertwiners ρ d τ, (∀ x, T x ∈ N) ∧ ∃ x, T x ∉ W := by
  classical
  obtain ⟨x₀, hx₀N, hx₀W⟩ := IsConcreteLE.exists_of_lt hWN
  -- the stable subspace `N` as a `(𝔤, K)`-module
  have hNs : PlaceComponent.IsStable ρ π N := hN
  let ρN := PlaceComponent.restrictCompact hNs
  let πN := PlaceComponent.restrictLie hNs
  have hgkN : IsComplexGKModule n ρN πN := PlaceComponent.isComplexGKModule_restrict hNs hgk
  have hadmN : IsAdmissibleGKModule ρN :=
    hadm.of_injective (N.subtype.intertwiningMap_of_isIntertwiningMap ρN ρ fun _ _ => rfl)
      Subtype.val_injective
  -- the quotient `Y = N / W`
  let W' : Submodule ℂ N := W.comap N.subtype
  have hW'κ : ∀ k, W' ≤ W'.comap (ρN k) := fun k x hx => hW.1 k x hx
  have hW'π : ∀ X, W' ≤ W'.comap (πN X) := fun X x hx => hW.2 X x hx
  let ρY := ρN.quotient W' hW'κ
  let πY := quotientLieAction πN W' hW'π
  let qY := W'.mkQ.intertwiningMap_of_isIntertwiningMap ρN ρY fun _ _ => rfl
  have hgkY : IsComplexGKModule n ρY πY :=
    hgkN.of_surjective qY W'.mkQ_surjective fun _ _ => rfl
  have hadmY : IsAdmissibleGKModule ρY :=
    hadmN.of_surjective hgkN.1 hgkN.2.1 qY W'.mkQ_surjective
  have hv0 : W'.mkQ ⟨x₀, hx₀N⟩ ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx₀W
  have htop : PlaceComponent.IsStable ρY πY ⊤ :=
    ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
  -- an irreducible subquotient `Q = N'' / S` of `Y`
  obtain ⟨N'', hN'', -, S, hSκ, hSπ, hirr⟩ :=
    exists_isIrreducibleGKModule_quotient ρY πY htop Submodule.mem_top hv0
  let ρ'' := PlaceComponent.restrictCompact hN''
  let π'' := PlaceComponent.restrictLie hN''
  have hgk'' : IsComplexGKModule n ρ'' π'' := PlaceComponent.isComplexGKModule_restrict hN'' hgkY
  have hadm'' : IsAdmissibleGKModule ρ'' :=
    hadmY.of_injective (N''.subtype.intertwiningMap_of_isIntertwiningMap ρ'' ρY fun _ _ => rfl)
      Subtype.val_injective
  let ρQ := ρ''.quotient S hSκ
  let πQ := quotientLieAction π'' S hSπ
  let qQ := S.mkQ.intertwiningMap_of_isIntertwiningMap ρ'' ρQ fun _ _ => rfl
  refine ⟨N'' ⧸ S, inferInstance, inferInstance, ρQ, πQ,
    hgk''.of_surjective qQ S.mkQ_surjective (fun _ _ => rfl), hirr,
    hadm''.of_surjective hgk''.1 hgk''.2.1 qQ S.mkQ_surjective, ?_, ?_⟩
  · -- scalars of `U(𝔤)` pass to the subquotient
    intro u c hu q
    obtain ⟨y'', rfl⟩ := S.mkQ_surjective q
    obtain ⟨y, hy⟩ := W'.mkQ_surjective (y'' : N ⧸ W')
    have h1 : ((envelopingAction π'' u y'' : N'') : N ⧸ W') = envelopingAction πY u y'' :=
      envelopingAction_intertwine π'' πY N''.subtype (fun _ _ => rfl) u y''
    have h2 : W'.mkQ (envelopingAction πN u y) = envelopingAction πY u (W'.mkQ y) :=
      envelopingAction_intertwine πN πY W'.mkQ (fun _ _ => rfl) u y
    have h3 : ((envelopingAction πN u y : N) : V) = envelopingAction π u y :=
      envelopingAction_intertwine πN π N.subtype (fun _ _ => rfl) u y
    have hyN : envelopingAction πN u y = c • y := Subtype.ext (by rw [h3, hu]; rfl)
    have hy'' : envelopingAction π'' u y'' = c • y'' := by
      apply Subtype.ext
      rw [h1, Submodule.coe_smul, ← hy, ← h2, hyN, map_smul]
    rw [← envelopingAction_intertwine π'' πQ S.mkQ (fun _ _ => rfl), hy'', map_smul]
  · -- nonzero `U(n)`-intertwiners into `Q` lift to `N`
    intro d τ ψ hψ hψ0
    obtain ⟨T'', hT'', hT''ψ⟩ :=
      hgk''.exists_lift_gkIntertwiner ρQ S.mkQ S.mkQ_surjective (fun _ _ => rfl) τ hψ
    have hTY : N''.subtype ∘ₗ T'' ∈ gkIntertwiners ρY d τ := fun k x => by
      simp only [LinearMap.comp_apply]
      rw [hT'' k x]
      rfl
    obtain ⟨T', hT', hT'Y⟩ :=
      hgkN.exists_lift_gkIntertwiner ρY W'.mkQ W'.mkQ_surjective (fun _ _ => rfl) τ hTY
    refine ⟨N.subtype ∘ₗ T', fun k x => ?_, fun x => (T' x).2, ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [hT' k x]
      rfl
    · by_contra hall
      push Not at hall
      refine hψ0 (LinearMap.ext fun x => ?_)
      have h0 : W'.mkQ (T' x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hall x)
      have h0' : ((T'' x : N'') : N ⧸ W') = 0 := by
        rw [← h0]
        exact (LinearMap.congr_fun hT'Y x).symm
      have hT0 : T'' x = 0 := Subtype.ext h0'
      rw [← hT''ψ, LinearMap.comp_apply, hT0, map_zero, LinearMap.zero_apply]

end Complex

end Langlands.Archimedean
