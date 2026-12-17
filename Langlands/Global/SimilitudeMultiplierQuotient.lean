import Langlands.Global.SimilitudeMultiplierFiberApproximation

/-! # The common quotient for the adelic multiplier -/
noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Langlands.Global

variable {A X Y : Type*} [Group A] [CommGroup X] [Group Y]
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- Conditions on a homomorphism for comparing quotients by rational subgroups. -/
structure HasOpenRationalImage (p : A →* X) (Γ : Subgroup A) (Δ : Subgroup X) : Prop where
  continuous : Continuous p
  isOpenMap : IsOpenMap p
  image : Γ.map p = Δ ⊓ p.range
  cover : ∀ y : X, ∃ x : A, y * (p x)⁻¹ ∈ Δ

variable [IsTopologicalGroup X] (π : X →* Y)
local notation "q" => QuotientGroup.mk' π.ker

/-- Rational image and coverage descend if the kernel itself admits rational
corrections in the kernel. -/
theorem HasOpenRationalImage.quotient {p : A →* X} {Γ : Subgroup A} {Δ : Subgroup X}
    (h : HasOpenRationalImage p Γ Δ)
    (hf : ∀ y : X, π y = 1 → ∃ x : A, y * (p x)⁻¹ ∈ Δ ∧ π (y * (p x)⁻¹) = 1) :
    HasOpenRationalImage ((q).comp p) Γ (Δ.map q) := by
  have hq : Continuous q := QuotientGroup.continuous_mk
  have ho : IsOpenMap q := QuotientGroup.isOpenMap_coe
  refine ⟨hq.comp h.continuous,ho.comp h.isOpenMap,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : p x ∈ Γ.map p := ⟨x,hx,rfl⟩
      rw [h.image] at hx'
      exact ⟨⟨p x,hx'.1,rfl⟩,x,rfl⟩
    · rintro ⟨⟨d,hd,rfl⟩,x,hx⟩
      have he : π (p x) = π d := congrArg (QuotientGroup.kerLift π) hx
      obtain ⟨z,hz,hz'⟩ := hf (p x * d⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
      have hm : p (x*z⁻¹) = (p x * d⁻¹ * (p z)⁻¹) * d := by
        rw [map_mul,map_inv,mul_right_comm _ (p z)⁻¹,mul_assoc (p x) d⁻¹ d,inv_mul_cancel,mul_one]
      have hr : p (x*z⁻¹) ∈ Γ.map p := by
        rw [h.image]
        exact ⟨hm.symm ▸ Δ.mul_mem hz hd, x*z⁻¹,rfl⟩
      obtain ⟨w,hw,hw'⟩ := hr
      refine ⟨w,hw,QuotientGroup.kerLift_injective π ?_⟩
      change π (p w) = π d
      rw [hw',hm,map_mul,hz',one_mul]
  · intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x,hx⟩ := h.cover u
    exact ⟨x,u*(p x)⁻¹,hx,by rw [map_mul,map_inv]; rfl⟩

omit [IsTopologicalGroup X] in
/-- The image of a subgroup is discrete in the quotient topology whenever it
maps into a discrete subgroup under the original homomorphism. -/
theorem isDiscrete_map_quotientKer (hc : Continuous π) (Δ : Subgroup X) (Λ : Subgroup Y)
    (hd : IsDiscrete (Λ : Set Y)) (h : ∀ x ∈ Δ, π x ∈ Λ) :
    IsDiscrete (Δ.map q : Set (X ⧸ π.ker)) := by
  have hcont : Continuous (QuotientGroup.kerLift π) :=
    (QuotientGroup.isQuotientMap_mk π.ker).continuous_iff.mpr hc
  apply (hd.preimage hcont.continuousOn (QuotientGroup.kerLift_injective π)).mono
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

end Langlands.Global

namespace Langlands.Shimura.AlgebraInvolution
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
local notation "T" => σ.rationalNormMultiplierNormOne hσ
local notation "π" => σ.sliceTargetMultiplier hσ
local notation "Δ" => σ.rationalNormMultiplierSubgroup hσ

/-- The multiplier image with its quotient topology from the norm-one torus. -/
abbrev sliceMultiplierQuotient := T ⧸ (π).toMonoidHom.ker

/-- Forget the reduced norm coordinate. -/
abbrev sliceMultiplierProjection : T →* σ.sliceMultiplierQuotient hσ :=
  QuotientGroup.mk' (π).toMonoidHom.ker

local notation "Q" => σ.sliceMultiplierQuotient hσ
local notation "q" => σ.sliceMultiplierProjection hσ

/-- The rational multiplier subgroup of the quotient. -/
abbrev rationalMultiplierImage : Subgroup Q := (Δ).map q

instance sliceMultiplierQuotient_t2Space : T2Space Q := by
  have : IsClosed ((π).toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage (π).continuous
  infer_instance

theorem isDiscrete_rationalMultiplierImage : IsDiscrete (σ.rationalMultiplierImage hσ : Set Q) := by
  apply isDiscrete_map_quotientKer (π).toMonoidHom (π).continuous Δ _
    (isDiscrete_rationalSubgroup ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp)
  rintro _ ⟨d,rfl⟩
  exact ⟨_,DFunLike.congr_fun (rational_naturality ℚ (σ.rationalNormMultiplierGroupScheme hσ)
    (σ.rationalNormMultiplierCharacter hσ)) d⟩

instance rationalMultiplierImage_discrete : DiscreteTopology (σ.rationalMultiplierImage hσ) :=
  SetLike.isDiscrete_iff_discreteTopology.mp (σ.isDiscrete_rationalMultiplierImage hσ)

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
local notation "χ" => σ.rationalNormMultiplierCharacter hσ

/-- The original slice maps to the common multiplier quotient. -/
abbrev sliceMultiplierMap : σ.SlicePoints →* Q := (q).comp (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom

theorem hasOpenRationalImage_sliceMultiplierMap :
    HasOpenRationalImage (σ.sliceMultiplierMap hσ b) σ.rationalSliceSubgroup
      (σ.rationalMultiplierImage hσ) := by
  let f := σ.rationalNormMultiplierHom b hσ
  have hf := σ.rationalNormMultiplierHom_comp_character b hσ
  have ho := σ.isOpenMap_rationalNormMultiplierHom b hσ
  have h : HasOpenRationalImage (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom
      σ.rationalSliceSubgroup Δ :=
    ⟨(σ.rationalNormMultiplierSliceMap b hσ).continuous,σ.isOpenMap_sliceMapOfCharacter b f χ hf ho,
      σ.map_rationalSliceSubgroup_normMultiplier b hσ,
      σ.exists_mul_sliceMapOfCharacter_inv_mem_rationalSubgroup b f χ hf
        (σ.exists_mul_rationalNormMultiplierAdelicMap_inv_mem_rationalSubgroup b hσ)⟩
  exact h.quotient (π).toMonoidHom (σ.exists_mul_sliceMap_inv_mem_multiplierFiber hσ b σ f hf ho
    (σ.rationalNormMultiplierHom_finiteCompletion_surjective b hσ))

variable (a : Bˣ) (ha : σ (a : B) = a)
local notation "τ" => σ.hermitianTwist a ha

/-- The twisted slice maps to the same multiplier quotient. -/
abbrev twistSliceMultiplierMap : (τ).SlicePoints →* Q :=
  (q).comp (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom

theorem hasOpenRationalImage_twistSliceMultiplierMap :
    HasOpenRationalImage (σ.twistSliceMultiplierMap hσ b a ha) (τ).rationalSliceSubgroup
      (σ.rationalMultiplierImage hσ) := by
  let f := σ.rationalTwistNormMultiplierHom b hσ a ha
  have hf := σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha
  have ho := σ.isOpenMap_rationalTwistNormMultiplierHom b hσ a ha
  have h : HasOpenRationalImage (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom
      (τ).rationalSliceSubgroup Δ :=
    ⟨(σ.rationalTwistNormMultiplierSliceMap b hσ a ha).continuous,
      (τ).isOpenMap_sliceMapOfCharacter b f χ hf ho,
      σ.map_rationalSliceSubgroup_twistNormMultiplier b hσ a ha,
      (τ).exists_mul_sliceMapOfCharacter_inv_mem_rationalSubgroup b f χ hf
        (σ.exists_mul_rationalTwistNormMultiplierAdelicMap_inv_mem_rationalSubgroup b hσ a ha)⟩
  exact h.quotient (π).toMonoidHom (σ.exists_mul_sliceMap_inv_mem_multiplierFiber hσ b τ f hf ho
    (σ.rationalTwistNormMultiplierHom_finiteCompletion_surjective b hσ a ha))

end Langlands.Shimura.AlgebraInvolution
