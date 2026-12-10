import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit

/-! # Weyl transport of a star realization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Covering.GenuineAutomorphic
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL map_permGL)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "G" => D.cocycle.Extension
local notation "γ(" w ")" => σ (permGL K w)

include hσ in
set_option maxHeartbeats 650000 in
/-- The conjugate by a rational Weyl lift of an adelic star subgroup is again the
restricted product of a family of local maximal abelian subgroups. -/
theorem exists_kpAdelicLocalProduct_weyl
    (w : Equiv.Perm (Fin r))
    {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H) :
    ∃ H' : ∀ v, Subgroup (D.localCocycle v).Extension,
      IsKPLocalMaximalAbelianFamily D H' ∧
      kpAdelicLocalProduct D H' =
        (kpAdelicLocalProduct D H).map (MulAut.conj (γ(w))).toMonoidHom := by
  obtain ⟨a, ha⟩ := D.coverMap_surjective (γ(w))
  let e (v : NumberFieldPlace K) := MulAut.conj (a v)
  let H' v := (H v).map (e v).toMonoidHom
  have ha_v (v : NumberFieldPlace K) :
      projection (D.localCocycle v) (a v) = permGL (placeCompletion K v) w := by
    change (a v).right = _
    rw [← kpAdelicGLEval_projection_coverMap D a v, ha, hσ, kpAdelicGLEval_rational, map_permGL]
  have hTor_inv (v : NumberFieldPlace K) {x : (D.localCocycle v).Extension}
      (hx : x ∈ kpLocalTorusPreimage D v) :
      (e v).symm x ∈ kpLocalTorusPreimage D v := by
    obtain ⟨t, ht⟩ := hx
    refine ⟨t ∘ w, ?_⟩
    change diagonalMatrixUnits _ (t ∘ w) = projection (D.localCocycle v) ((a v)⁻¹ * x * a v)
    rw [map_mul, map_mul, map_inv, ha_v, ← ht, permGL_inv_mul_diagonalMatrixUnits_mul]
  have hTor (v : NumberFieldPlace K) {x : (D.localCocycle v).Extension}
      (hx : x ∈ kpLocalTorusPreimage D v) : e v x ∈ kpLocalTorusPreimage D v := by
    obtain ⟨t, ht⟩ := hx
    refine ⟨t ∘ w.symm, ?_⟩
    change diagonalMatrixUnits _ (t ∘ w.symm) = projection (D.localCocycle v) (a v * x * (a v)⁻¹)
    rw [map_mul, map_mul, map_inv, ha_v, ← ht]
    have hp : permGL (placeCompletion K v) w.symm = (permGL (placeCompletion K v) w)⁻¹ :=
      Units.ext rfl
    simpa only [hp, inv_inv] using
      (permGL_inv_mul_diagonalMatrixUnits_mul w.symm t).symm
  refine ⟨H', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hTor v (hH.1 v hy)
  · intro v x hx y hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ((e v).map_mul x y).symm.trans
      ((congrArg (e v) (hH.2.1 v x hx y hy)).trans ((e v).map_mul y x))
  · intro v J hJ hJT hJc
    have hpre : H v ≤ J.comap (e v).toMonoidHom := fun x hx => hJ ⟨x, hx, rfl⟩
    have hpreT : J.comap (e v).toMonoidHom ≤ kpLocalTorusPreimage D v := by
      intro x hx
      have hxT : e v x ∈ kpLocalTorusPreimage D v := hJT hx
      simpa only [MulEquiv.symm_apply_apply] using hTor_inv v hxT
    have hprec : ∀ x ∈ J.comap (e v).toMonoidHom, ∀ y ∈ J.comap (e v).toMonoidHom,
        x * y = y * x := by
      intro x hx y hy
      apply (e v).injective
      simpa only [map_mul] using hJc (e v x) hx (e v y) hy
    have hmax := hH.2.2.1 v _ hpre hpreT hprec
    intro x hx
    refine ⟨(e v).symm x, hmax ?_, (e v).apply_symm_apply x⟩
    change e v ((e v).symm x) ∈ J
    rwa [MulEquiv.apply_symm_apply]
  · filter_upwards [hH.2.2.2, a.property] with v hv hav x hx
    have hmem : (e v).symm x ∈ D.liftedLevel v :=
      mul_mem (mul_mem (inv_mem hav) hx.1) hav
    exact ⟨(e v).symm x, hv ⟨hmem, hTor_inv v hx.2⟩, (e v).apply_symm_apply x⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      let z := a⁻¹ * y * a
      have hz : z ∈ kpRestrictedLocalSubgroup D H := by
        intro v
        obtain ⟨b, hb, he⟩ := hy v
        change (e v).symm (y v) ∈ H v
        change e v b = y v at he
        rwa [← he, MulEquiv.symm_apply_apply]
      refine ⟨D.coverMap z, ⟨z, hz, rfl⟩, ?_⟩
      change (γ(w)) * D.coverMap (a⁻¹ * y * a) * (γ(w))⁻¹ = D.coverMap y
      rw [map_mul, map_mul, map_inv, ha]
      group
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨a * z * a⁻¹, fun v => ⟨z v, hz v, rfl⟩, ?_⟩
      change D.coverMap (a * z * a⁻¹) = γ(w) * D.coverMap z * (γ(w))⁻¹
      rw [map_mul, map_mul, map_inv, ha]

section Characters

variable (w : Equiv.Perm (Fin r))

local notation "weylSubgroup(" H ")" => Subgroup.map ((MulAut.conj (γ(w))) : G →* G) H

/-- The star character transported by a rational Weyl lift. -/
def kpStarWeylCharacter {H : Subgroup G} (χ : H →* ℂˣ) : weylSubgroup(H) →* ℂˣ :=
  χ.comp (MulEquiv.subgroupMap (MulAut.conj (γ(w))) H).symm.toMonoidHom

omit [NeZero n] in
theorem kpStarWeylCharacter_apply_eq {H : Subgroup G} (χ : H →* ℂˣ) (h : H)
    (h' : weylSubgroup(H))
    (hh' : (h' : G) = γ(w) * h * (γ(w))⁻¹) :
    kpStarWeylCharacter D σ w χ h' = χ h := by
  let e := MulEquiv.subgroupMap (MulAut.conj (γ(w))) H
  change χ (e.symm h') = χ h
  apply congrArg χ
  apply e.injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext hh'

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))

local notation "M" => kpPowerCenterPreimage D c

include hOpen in
/-- The transported character extends the Weyl conjugate of the power-center character
and is trivial on the rational diagonal elements of the conjugate subgroup. -/
theorem IsKPStarCharacter.weyl {H : Subgroup G} {hc : M ≤ H} {hc' : M ≤ weylSubgroup(H)}
    {χ : H →* ℂˣ} {ω ω' : M →* ℂˣ} (hχ : IsKPStarCharacter D c σ H hc ω χ)
    (hω : IsConjugateCharacter (γ(w)) ω ω') :
    IsKPStarCharacter D c σ weylSubgroup(H) hc' ω' (kpStarWeylCharacter D σ w χ) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let H' := weylSubgroup(H)
  let e : H ≃* H' := MulEquiv.subgroupMap (MulAut.conj (γ(w))) H
  have he (h : H') : (e.symm h : G) = (γ(w))⁻¹ * h * γ(w) := rfl
  have hcont : Continuous e.symm := by
    apply Continuous.subtype_mk
    change Continuous fun h : H' => (e.symm h : G)
    simp only [he]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  refine ⟨hχ.1.comp hcont, ?_, ?_⟩
  · intro m
    let m₀ : M := ⟨(γ(w))⁻¹ * m * γ(w),
      (Subgroup.mem_normalizer_iff''.mp hω.choose m).mp m.2⟩
    change χ (e.symm ⟨m, hc' m.2⟩) = ω' m
    rw [hω.apply_eq (m₀ := m₀) rfl]
    exact (congrArg χ (Subtype.ext (he ⟨m, hc' m.2⟩))).trans (hχ.2.1 m₀)
  · intro t h hh
    change χ (e.symm h) = 1
    apply hχ.2.2 (t ∘ w)
    rw [he, hh, ← map_inv, ← map_mul, ← map_mul, permGL_inv_mul_diagonalMatrixUnits_mul]

end Characters

end Langlands.KazhdanPatterson
