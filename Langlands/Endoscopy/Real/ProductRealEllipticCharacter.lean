import Langlands.Endoscopy.Real.ProductRealEllipticWeights

/-! # Genuine characters of elliptic weight cocycles -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean TorusCocycle
open scoped RealReductive

universe u v r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ}

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
  {β : LRep .archimedean RealWeil s.NO} {m : ℕ} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {e d : Index s → ℤ}

/-- The genuine character in the system `Q` obtained from the ordinary torus
character with exponent `e` shifted by the half-sum of the frame. -/
def ellipticCharacter (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (e : Index s → ℤ) : R.rhoCover 𝔥 Q →* ℂˣ :=
  R.rhoCoverCharacter 𝔥 Q (adapt P Q ((torusBase e).comp (F.toTorus hc ht)))

theorem ellipticCharacter_genuine (F : Frame R 𝔥 P s) (e : Index s → ℤ) :
    R.IsGenuineRhoCoverCharacter 𝔥 Q (F.ellipticCharacter hc ht Q e) :=
  isGenuineRhoCoverCharacter_rhoCoverCharacter Q
    (((continuous_torusBase e).comp (F.continuous_toTorus hc ht)).div' (continuous_rhoShiftCharacter P Q))

theorem ellipticCharacter_self (F : Frame R 𝔥 P s) (e : Index s → ℤ) :
    F.ellipticCharacter hc ht P e = F.weightLift e := by
  rw [ellipticCharacter, torusBase_comp, weightLift]
  congr 1
  refine MonoidHom.ext fun t => ?_
  simp only [adapt, MonoidHom.div_apply, rhoShiftCharacter_apply, Finset.sdiff_self,
    Finset.prod_empty, div_one]

include hP hQ in
theorem ellipticCharacter_differential (F : Frame R 𝔥 P s) (hx : Discrete D x k)
    (he : SignedSpectrum x e) :
    R.IsRhoCoverDifferential 𝔥 Q (F.ellipticCharacter hc ht Q e) (F.weightForm e) := by
  obtain ⟨p,b,hd,_,hb⟩ := F.torusBase_position hc ht hx he
  rw [ellipticCharacter, hb, hd]
  exact isRhoCoverDifferential_rhoCoverCharacter hh
    (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hQ (F.adapt_exp ht hP hQ k p b)

include hP hQ in
theorem ellipticCharacter_inj (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (he : SignedSpectrum x e) (hd : SignedSpectrum x d)
    (h : F.ellipticCharacter hc ht Q e = F.ellipticCharacter hc ht Q d) : e = d := by
  have h₁ := F.ellipticCharacter_differential hc ht hP hQ hx he
  have h₂ := F.ellipticCharacter_differential hc ht hP hQ hx hd
  rw [h] at h₁
  have heq : F.weightForm e = F.weightForm d := by
    refine LinearMap.ext fun X => ?_
    have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
      fun _ => exists_cartanZeroToCartan_eq (fun _ =>
        R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
          (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
    obtain ⟨Y,rfl⟩ := hs X
    exact isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra h₁ h₂ Y
  funext i
  have hi : (e i : ℝ) = d i := Fintype.linearIndependent_iffₛ.mp hind
    (fun j => (e j : ℝ)) (fun j => (d j : ℝ)) heq i
  exact_mod_cast hi

private theorem weylMap_one (t : R.rhoCover 𝔥 Q) : wm 1 t = t := by
  let N := Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  change wm ((1 : N) : Wc) t = t
  rw [rhoCoverWeylMap_mk, rhoCoverWeylHom_one]

variable (hβ : IsOrthogonalImage φ.toFull β) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
  (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) (hx : Discrete D x k)
  (ha : AngularFactors s x α β)

include hβ hx ha in
theorem EllipticParameter.translate (h : F.EllipticParameter hc ht hQ φ τ) :
    ∃ (w : Wc) (e : Index s → ℤ), SignedSpectrum x e ∧ τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  obtain ⟨w,b,_,f,hf,hb,hw⟩ := h.2
  obtain ⟨e,he,he'⟩ := (b.lift_class_iff hx ha).mp (hb.class_eq hf hβ)
  rw [(cohomologous_ofWeights _ _).mp he] at hw
  exact ⟨w,e,he',hw⟩

include hP hβ hx ha in
theorem EllipticParameter.translate_unique (h : F.EllipticParameter hc ht hQ φ τ)
    (hind : LinearIndependent ℝ F.form) :
    ∃ w : Wc, ∃! e : Index s → ℤ, SignedSpectrum x e ∧ τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  obtain ⟨w,e,he,hw⟩ := h.translate hc ht hQ hβ hx ha
  exact ⟨w,e,⟨he,hw⟩,fun d hd => ellipticCharacter_inj hc ht hP hQ hind hx hd.1 he (hd.2.symm.trans hw)⟩

include hβ hφ hfin hs hx ha in
theorem ellipticParameter_of_translate (he : SignedSpectrum x e) {w : Wc}
    (hw : τ.comp (wm w) = F.ellipticCharacter hc ht Q e) : F.EllipticParameter hc ht hQ φ τ := by
  have hg := F.ellipticCharacter_genuine (Q := Q) hc ht e
  rw [← hw] at hg
  have hg' : R.IsGenuineRhoCoverCharacter 𝔥 Q ((τ.comp (wm w)).comp (wm w⁻¹)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh (w⁻¹).out hQ hg
  have hh' : (τ.comp (wm w)).comp (wm w⁻¹) = τ := by
    refine MonoidHom.ext fun t => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← rhoCoverWeylMap_mul, inv_mul_cancel,
      weylMap_one hc ht hQ]
  rw [hh'] at hg'
  obtain ⟨f,hf,_,_⟩ := exists_ellipticLift hφ hfin
  refine ⟨hg',w,ofWeights e,hβ.degree,f,hf,(factors_ofWeights_iff hβ hφ hfin hs hx ha e hf).mpr he,?_⟩
  rw [character_ofWeights]
  exact hw

include hβ hφ hfin hs hx ha in
theorem ellipticParameter_iff_translate : F.EllipticParameter hc ht hQ φ τ ↔
    ∃ (w : Wc) (e : Index s → ℤ), SignedSpectrum x e ∧ τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  refine ⟨fun h => h.translate hc ht hQ hβ hx ha,?_⟩
  rintro ⟨w,e,he,hw⟩
  exact ellipticParameter_of_translate hc ht hQ hβ hφ hfin hs hx ha he hw

include hβ hφ hfin hs hx ha in
theorem ellipticParameter_character (F : Frame R 𝔥 P s) (he : SignedSpectrum x e) :
    F.EllipticParameter hc ht hQ φ (F.ellipticCharacter hc ht Q e) := by
  refine ellipticParameter_of_translate hc ht hQ hβ hφ hfin hs hx ha he (w := 1) ?_
  exact MonoidHom.ext fun t => by rw [MonoidHom.comp_apply, weylMap_one hc ht hQ]

include hβ hφ hfin hs ha in
theorem ellipticParameter_ordered (F : Frame R 𝔥 P s) :
    F.EllipticParameter hc ht hQ φ (F.ellipticCharacter hc ht Q hx.chamber.ordered) :=
  F.ellipticParameter_character hc ht hQ hβ hφ hfin hs hx ha (hx.chamber.ordered_spectrum hx)

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
