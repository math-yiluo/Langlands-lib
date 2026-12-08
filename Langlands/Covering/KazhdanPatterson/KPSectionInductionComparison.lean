import Langlands.Covering.KazhdanPatterson.KPSectionTorusRegularity

/-! # Transferring a torus comparison to Borel-induced sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.Global NumberField
open scoped _root_.Topology

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s) (hp : Continuous p)
  (T : Subgroup E) (hTT : T ≤ borelTorusPreimage p) (hT : T ≤ borelPreimage p)

/-- Taking the normalized torus slice of a Borel-induced section at a fixed point is
linear and lands in the torus representation induced from its inducing character. -/
def kpBorelInducedTorusSlice (M : Subgroup E) (hM : M ≤ T) (χ : M →* ℂˣ) (g : E) :
    borelInducedFunctions p U M (hM.trans hT) χ →ₗ[ℂ] kpTorusInducedFunctions p T M hM χ where
  toFun f := ⟨kpSectionTorusSlice p T hT f g,
    kpSectionTorusSlice_mem_kpTorusInducedFunctions p hp T M hTT hT hM χ
      f.property.1 f.property.2.2.1 f.property.2.2.2.1 g⟩
  map_add' f f' := by
    apply Subtype.ext
    funext t
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext t
    change _ * (c * f.val ((t : E) * g)) = c * (_ * f.val ((t : E) * g))
    ring

@[simp]
theorem kpBorelInducedTorusSlice_one (M : Subgroup E) (hM : M ≤ T) (χ : M →* ℂˣ)
    (f : borelInducedFunctions p U M (hM.trans hT) χ) (g : E) :
    (kpBorelInducedTorusSlice U hp T hTT hT M hM χ g f).val 1 = f.val g := by
  have h₁ : (⟨((1 : T) : E), hT (1 : T).2⟩ : borelPreimage p) = 1 := rfl
  change (borelHalfModulus p ⟨((1 : T) : E), hT (1 : T).2⟩ : ℂ)⁻¹ * f.val (↑(1 : T) * g) = _
  rw [h₁, map_one, Units.val_one, inv_one, Subgroup.coe_one, one_mul, one_mul]

variable {M N : Subgroup E} (hM : M ≤ T) (hN : N ≤ T)
  (χ : M →* ℂˣ) (ψ : N →* ℂˣ)

local notation "V₁" => kpTorusInducedFunctions p T M hM χ
local notation "V₂" => kpTorusInducedFunctions p T N hN ψ
local notation "W₁" => borelInducedFunctions p U M (hM.trans hT) χ
local notation "W₂" => borelInducedFunctions p U N (hN.trans hT) ψ
local notation "slice₁" => kpBorelInducedTorusSlice U hp T hTT hT M hM χ

/-- Apply a linear map on the torus to the slice at each point, then evaluate at the
identity of the torus. This gives a linear map to functions on the cover. -/
def kpSectionTorusMap (A : V₁ →ₗ[ℂ] V₂) : W₁ →ₗ[ℂ] (E → ℂ) :=
  LinearMap.pi fun g => (LinearMap.proj (1 : T)).comp
    (Submodule.subtype V₂ |>.comp (A.comp (slice₁ g)))

variable {U hp T hTT hT hM hN χ ψ}
variable (A : kpTorusInducedFunctions p T M hM χ →ₗ[ℂ] kpTorusInducedFunctions p T N hN ψ)

private theorem kpSectionTorusMap_hasFiniteLevel (f : W₁) :
    HasFiniteLevel p (kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f) := by
  filter_upwards [f.property.2.2.1] with y hy hfin g
  have h : slice₁ (g * y) f = slice₁ g f := by
    apply Subtype.ext
    funext t
    change kpSectionTorusSlice p T hT f (g * y) t = kpSectionTorusSlice p T hT f g t
    rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, ← mul_assoc, hy hfin]
  exact congrArg (fun v : V₁ => (A v).val 1) h

private theorem kpBorelInducedTorusSlice_translate (f : W₁) (g : E) (t : T) :
    slice₁ ((t : E) * g) f =
      (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ) • kpTorusInducedRepresentation p T M hM χ t (slice₁ g f) := by
  apply Subtype.ext
  funext x
  change kpSectionTorusSlice p T hT f ((t : E) * g) x =
    (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ) * kpSectionTorusSlice p T hT f g (x * t)
  rw [kpSectionTorusSlice_mul_right, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

/-- The torus slice of the transformed function is the transform of the original slice
when the torus comparison commutes with right translations. -/
theorem kpSectionTorusSlice_kpSectionTorusMap
    (hA : ∀ t f, A (kpTorusInducedRepresentation p T M hM χ t f) =
      kpTorusInducedRepresentation p T N hN ψ t (A f)) (f : W₁) (g : E) :
    kpSectionTorusSlice p T hT (kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f) g =
      (A (slice₁ g f) : T → ℂ) := by
  funext t
  change (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ *
    (A (slice₁ ((t : E) * g) f)).val 1 = (A (slice₁ g f)).val t
  rw [kpBorelInducedTorusSlice_translate f g t, A.map_smul, hA]
  change (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ *
    ((borelHalfModulus p ⟨t, hT t.2⟩ : ℂ) * (A (slice₁ g f)).val (1 * t)) = _
  rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul, one_mul]

private theorem kpSectionTorusMap_inducedLaw
    (hA : ∀ t f, A (kpTorusInducedRepresentation p T M hM χ t f) =
      kpTorusInducedRepresentation p T N hN ψ t (A f))
    (hU : ∀ (t : T) {a b : ℕ} (hab : a + b = r) (y : AdelicBlockUnipotent K a b),
      ∃ y', (t : E) * U.lift hab y * (t : E)⁻¹ = U.lift hab y')
    (f : W₁) :
    IsBorelInducedLaw p U N (hN.trans hT) ψ (kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f) := by
  let φ := kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f
  refine ⟨fun m g => ?_, fun {a b} hab y g => ?_⟩
  · let t : T := ⟨m, hN m.2⟩
    have h := (A (slice₁ g f)).property.2.2 m 1
    change (A (slice₁ g f)).val (t * 1) = (ψ m : ℂ) * φ g at h
    rw [mul_one, ← congrFun (kpSectionTorusSlice_kpSectionTorusMap A hA f g) t] at h
    change (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ * φ (m * g) = (ψ m : ℂ) * φ g at h
    change φ (m * g) = (ψ m : ℂ) * (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ) * φ g
    calc
      φ (m * g) = (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ) *
          ((borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ * φ (m * g)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
      _ = _ := by rw [h]; ring
  · have h : slice₁ (U.lift hab y * g) f = slice₁ g f := by
      apply Subtype.ext
      funext t
      obtain ⟨y', hy'⟩ := hU t hab y
      have hmul : (t : E) * (U.lift hab y * g) = U.lift hab y' * ((t : E) * g) := by
        rw [← hy']
        group
      change kpSectionTorusSlice p T hT f (U.lift hab y * g) t = kpSectionTorusSlice p T hT f g t
      rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, hmul, f.property.2.2.2.2 hab y']
    exact congrArg (fun v : V₁ => (A v).val 1) h

private theorem kpSectionTorusMap_regular (f : W₁)
    (hloc : ∀ g, ∃ V ∈ 𝓝 g, ∃ W : Submodule ℂ V₁,
      FiniteDimensional ℂ W ∧ ∀ z ∈ V, slice₁ z f ∈ W) :
    Continuous (kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f) ∧
      IsArchimedeanSmooth p (kpSectionTorusMap U hp T hTT hT hM hN χ ψ A f) := by
  apply regular_of_eventually_eq_kpSectionTorusSlice_sum T hT f.property.1 f.property.2.1
  intro g
  obtain ⟨V, hV, W, hW, hlocW⟩ := hloc g
  let := hW
  let j : W →ₗ[ℂ] (T → ℂ) := Submodule.subtype V₁ |>.comp W.subtype
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj (1 : T)).comp
    (Submodule.subtype V₂ |>.comp (A.comp W.subtype))
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨F, c, hc⟩ := exists_finset_pointEvaluations_of_finiteDimensional (V := W) j hj L
  refine ⟨F, c, ?_⟩
  filter_upwards [hV] with z hz
  exact hc ⟨slice₁ z f, hlocW z hz⟩

local notation "slice₂" => kpBorelInducedTorusSlice U hp T hTT hT N hN ψ

/-- An equivariant linear equivalence on torus-induced functions lifts to the
Borel-induced sections if the target torus representation has finite-dimensional
fixed spaces at the indicated finite levels and the lifted unipotent groups are
preserved by conjugation by the torus. -/
theorem exists_kpSectionTorusMap_linearEquiv (e : V₁ ≃ₗ[ℂ] V₂)
    (he : ∀ t f, e (kpTorusInducedRepresentation p T M hM χ t f) =
      kpTorusInducedRepresentation p T N hN ψ t (e f))
    (hU : ∀ (t : T) {a b : ℕ} (hab : a + b = r) (y : AdelicBlockUnipotent K a b),
      ∃ y', (t : E) * U.lift hab y * (t : E)⁻¹ = U.lift hab y')
    (hfinite : ∀ V ∈ 𝓝 (1 : T), FiniteDimensional ℂ (kpTorusRightInvariantSubmodule p T V₂ V)) :
    ∃ e' : W₁ ≃ₗ[ℂ] W₂,
      ∀ f, (e' f).val = kpSectionTorusMap U hp T hTT hT hM hN χ ψ e.toLinearMap f := by
  let forward := kpSectionTorusMap U hp T hTT hT hM hN χ ψ e.toLinearMap
  let backward := kpSectionTorusMap U hp T hTT hT hN hM ψ χ e.symm.toLinearMap
  have heinv (t : T) (f : V₂) :
      e.symm (kpTorusInducedRepresentation p T N hN ψ t f) =
        kpTorusInducedRepresentation p T M hM χ t (e.symm f) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hforward (f : W₁) : forward f ∈ W₂ := by
    have hfl : HasFiniteLevel p (forward f) := kpSectionTorusMap_hasFiniteLevel e.toLinearMap f
    have hcan (g : E) : kpSectionTorusSlice p T hT (forward f) g = (e (slice₁ g f)).val :=
      kpSectionTorusSlice_kpSectionTorusMap e.toLinearMap he f g
    have hreg := kpSectionTorusMap_regular (hp := hp) (hTT := hTT) (hT := hT) e.toLinearMap f (by
      intro g
      obtain ⟨V, hV, B, hB, hVB⟩ :=
        exists_nhds_kpSectionTorusSlice_rightInvariant hp T hTT hT hfl g
      let Z := kpTorusRightInvariantSubmodule p T V₂ B
      let Y := Z.comap e.toLinearMap
      let i : Y →ₗ[ℂ] Z := (e.toLinearMap.comp Y.subtype).codRestrict Z (fun f => f.property)
      have hi : Function.Injective i := fun _ _ h =>
        Subtype.ext (e.injective (congrArg Subtype.val h))
      have hdim : FiniteDimensional ℂ Y :=
        @FiniteDimensional.of_injective ℂ Y _ _ _ Z _ _ i hi (hfinite B hB)
      refine ⟨V, hV, Y, hdim, fun z hz => ?_⟩
      intro u hu hinf t
      change (e (slice₁ z f)).val (t * u) = (e (slice₁ z f)).val t
      rw [← hcan z]
      exact hVB z hz u hu hinf t)
    exact ⟨hreg.1, hreg.2, hfl, kpSectionTorusMap_inducedLaw e.toLinearMap he hU f⟩
  have hbackward (f : W₂) : backward f ∈ W₁ := by
    have hreg := kpSectionTorusMap_regular (hp := hp) (hTT := hTT) (hT := hT) e.symm.toLinearMap f (by
      intro g
      obtain ⟨V, hV, B, hB, hVB⟩ :=
        exists_nhds_kpSectionTorusSlice_rightInvariant hp T hTT hT f.property.2.2.1 g
      exact ⟨V, hV, kpTorusRightInvariantSubmodule p T V₂ B, hfinite B hB, hVB⟩)
    exact ⟨hreg.1, hreg.2, kpSectionTorusMap_hasFiniteLevel e.symm.toLinearMap f,
      kpSectionTorusMap_inducedLaw e.symm.toLinearMap heinv hU f⟩
  let F : W₁ →ₗ[ℂ] W₂ := forward.codRestrict W₂ hforward
  let G : W₂ →ₗ[ℂ] W₁ := backward.codRestrict W₁ hbackward
  have hF (f : W₁) (g : E) : slice₂ g (F f) = e (slice₁ g f) :=
    Subtype.ext (kpSectionTorusSlice_kpSectionTorusMap e.toLinearMap he f g)
  have hG (f : W₂) (g : E) : slice₁ g (G f) = e.symm (slice₂ g f) :=
    Subtype.ext (kpSectionTorusSlice_kpSectionTorusMap e.symm.toLinearMap heinv f g)
  refine ⟨{ F with invFun := G, left_inv := ?_, right_inv := ?_ }, fun _ => rfl⟩
  · intro f
    apply Subtype.ext
    funext g
    change (e.symm (slice₂ g (F f))).val 1 = f.val g
    rw [hF, e.symm_apply_apply, kpBorelInducedTorusSlice_one]
  · intro f
    apply Subtype.ext
    funext g
    change (e (slice₁ g (G f))).val 1 = f.val g
    rw [hG, e.apply_symm_apply, kpBorelInducedTorusSlice_one]

end Langlands.KazhdanPatterson
