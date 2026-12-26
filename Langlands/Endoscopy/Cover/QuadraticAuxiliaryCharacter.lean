import Langlands.Endoscopy.Cover.QuadraticAuxiliaryTransfer
import Langlands.Endoscopy.Cover.EndoscopicSL2ComparisonProof
import Langlands.Endoscopy.EllipticSL2.ComparisonCharacter

/-! # Genuine characters of the elliptic auxiliary pullback from Weil cocycles -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 Langlands.GroupTheory
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)

local notation "P" => Pullback (GroupExtension.rightHom (coverExtension hl))
  (GroupExtension.rightHom (inducedExtension d))
local notation "S" => pullbackExtension (coverExtension hl) (GroupExtension.rightHom (inducedExtension d))

/-- The splitting over the induced torus from the degree-two coroot. -/
def auxiliaryPullbackSection : (Extension d)ˣ →ₜ* P where
  toMonoidHom := (swapLifts hl).symm.toMonoidHom.comp (auxiliarySection d)
  continuous_toFun := by
    have h : Continuous (swapLifts hl).symm := by
      exact (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk
        (fun p : auxiliaryPullback d => p.property.symm)
    exact h.comp (auxiliarySection_continuous d)

/-- The inverse section character multiplied by the lift sign, using the matrix
topology on the norm-one torus. -/
def auxiliaryGenuine (η : (Extension d)ˣ →ₜ* ℂˣ) : GenuineCharacter (S).inl :=
  ⟨⟨(auxiliaryMu η.toMonoidHom⁻¹ hl).comp (swapLifts hl).toMonoidHom,
    ((liftSign_continuous hl).comp continuous_subtype_val.fst).mul
      (η.continuous.comp continuous_subtype_val.snd).inv⟩,
    (comparing hl η.toMonoidHom⁻¹).genuine⟩

/-- A continuous character of the induced torus determines a genuine character
by prescribing its inverse on the splitting. -/
def auxiliaryGenuineEquiv : ((Extension d)ˣ →ₜ* ℂˣ) ≃ GenuineCharacter (S).inl where
  toFun := auxiliaryGenuine hl
  invFun μ := (μ.val.comp (auxiliaryPullbackSection hl))⁻¹
  left_inv η := by
    apply ContinuousMonoidHom.ext
    intro y
    change (auxiliaryMu η.toMonoidHom⁻¹ hl (auxiliarySection d y))⁻¹ = η y
    rw [auxiliaryMu_section, MonoidHom.inv_apply, inv_inv]
    rfl
  right_inv μ := by
    let ν := (μ.val.comp (auxiliaryPullbackSection hl))⁻¹
    let ξ := auxiliaryGenuine hl ν
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro p
    let y := p.val.2
    let q := auxiliaryPullbackSection hl y
    have hmem : p / q ∈ (S).inl.range := by
      rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div]
      exact div_self' y
    obtain ⟨a, ha⟩ := hmem
    have he : ξ.val (p / q) = μ.val (p / q) := by rw [← ha, ξ.property, μ.property]
    have hq : ξ.val q = μ.val q := by
      change auxiliaryMu ν.toMonoidHom⁻¹ hl (auxiliarySection d y) = _
      rw [auxiliaryMu_section, MonoidHom.inv_apply]
      exact inv_inv (μ.val q)
    rw [map_div, map_div, hq] at he
    exact div_left_injective he

variable {u : Fˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- The comparing character for the auxiliary embedding defined by `r`. -/
def weilMu : GenuineCharacter (S).inl := auxiliaryGenuineEquiv hl (auxiliaryCharacter hr)

theorem weilMu_apply (p : P) :
    (weilMu hl hr).val p = auxiliaryMu (auxiliaryTwist hr).toMonoidHom hl (swapLifts hl p) := rfl

theorem weilMu_section (y : (Extension d)ˣ) :
    (weilMu hl hr).val (auxiliaryPullbackSection hl y) = (r (unitLift d u y)).1⁻¹ :=
  auxiliaryMu_section (auxiliaryTwist hr).toMonoidHom hl y

theorem weilMu_comparing :
    IsComparingCharacter (coverExtension hl) (inducedExtension d) (rootsOfUnity 2 ℂ).subtype
      (lambdaOne (auxiliaryTwist hr).toMonoidHom) (weilMu hl hr).val.toMonoidHom :=
  comparing hl (auxiliaryTwist hr).toMonoidHom

/-- All genuine characters occur. The extra coordinate records the first
coordinate at the chosen lift of the nontrivial automorphism. -/
def auxiliaryCocycleGenuineEquiv (u : Fˣ) :
    {f : Relative d u → ℂˣ × ℂˣ // IsAuxiliaryCocycle (parity d u).ker (parity_index d u) f} ≃
      GenuineCharacter (S).inl × ℂˣ :=
  (auxiliaryCocycleEquiv d u).trans (Equiv.prodCongr (auxiliaryGenuineEquiv hl) (Equiv.refl _))

theorem auxiliaryCocycleGenuineEquiv_apply :
    auxiliaryCocycleGenuineEquiv hl u ⟨r,hr⟩ = (weilMu hl hr, (r (flipLift d u)).1) := rfl

theorem weilMu_eq_iff {u' : Fˣ} {r' : Relative d u' → ℂˣ × ℂˣ}
    (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r') :
    weilMu hl hr = weilMu hl hr' ↔ auxiliaryCharacter hr = auxiliaryCharacter hr' :=
  (auxiliaryGenuineEquiv hl).injective.eq_iff

variable {χ : (Extension d)ˣ →ₜ* ℂˣ} (hχ : IsChi d χ.toMonoidHom)

theorem weilMu_rootChi (p : P) :
    (weilMu hl hr).val p = rootChi hχ p.val.1 * auxiliaryThirdTwo hχ hr p.val.2 := by
  rw [weilMu_apply, auxiliaryThirdTwo_apply]
  exact auxiliaryMu_rootChi (auxiliaryTwist hr).toMonoidHom hl hχ
    ((hχ.comparison_iff _).mpr rfl) (swapLifts hl p)

/-- The χ-character on the root cover with the matrix topology. -/
def sectionRootChi : GenuineCharacter (coverExtension hl).inl :=
  ⟨⟨rootChi hχ, by
    change Continuous (rootChi hχ)
    unfold rootChi
    rw [MonoidHom.coe_comp]
    apply Continuous.comp
    · rw [(QuotientGroup.isQuotientMap_mk (scalarNorms d)).continuous_iff]
      exact χ.continuous
    · exact continuous_subtype_val.snd⟩,
    (chiGenuine hl hχ χ.continuous).property⟩

theorem weilMu_characterComparison (y : (Extension d)ˣ) :
    (characterComparison hl (auxiliaryTwist hr) (sectionRootChi hl hχ)).val y =
      (auxiliaryThirdTwo hχ hr y)⁻¹ := by
  have h := characterComparison_apply hl (auxiliaryTwist hr) (sectionRootChi hl hχ)
    (auxiliarySection d y)
  have he := weilMu_rootChi hl hr hχ (auxiliaryPullbackSection hl y)
  rw [weilMu_apply] at he
  change auxiliaryMu (auxiliaryTwist hr).toMonoidHom hl (auxiliarySection d y) =
    rootChi hχ (rootSection d (hilbertMap d y)) * auxiliaryThirdTwo hχ hr y at he
  rw [he] at h
  refine mul_right_cancel (h.trans ?_)
  rw [mul_left_comm, inv_mul_cancel, mul_one]
  rfl

variable (hu : u ∉ normSubgroup d) (s : Fˣ) (v : AbsoluteValue F ℝ) (t : Fˣ)

include hu in
theorem auxiliaryDeltaZero_withLift (p : P) (q : rootCover d)
    (hpq : rootProjection d p.val.1 = rootProjection d q) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ hr s v t p.val.2 δ =
      withLift hl t p.val.1 q δ * ((weilMu hl hr).val p : ℂ) * rootFactor v δ := by
  rw [withLift_eq hl t _ _ δ hpq, weilMu_apply]
  exact auxiliaryDeltaZero_root hχ hr s hl hu v t (swapLifts hl p) δ

end Langlands.Endoscopy.Cover.EndoscopicSL2
