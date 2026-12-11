import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.ReductiveRealizationInfinitesimalCharacter

/-! # Limits of discrete series under equivalences of linear realizations -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (hD : R.dagger = S.dagger)

include he in
private theorem toUnits_on_symm (h : H) :
    R.toUnits (e.symm h) = S.toUnits h :=
  (he (e.symm h)).symm.trans (congrArg S.toUnits (e.apply_symm_apply h))

local notation "j" => R.complexLieAlgEquivOfToUnitsEquiv S e he
local notation "kEq" => R.maximalCompactEquivOfToUnitsEquiv e S he hD

include he in
private theorem complexLieAlgEquivOfToUnitsEquiv_symm_comp_apply (Y : R.complexLieAlgebra) :
    S.complexLieAlgEquivOfToUnitsEquiv R e.symm (R.toUnits_on_symm S e he) (j Y) = Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
      simp only [complexLieAlgEquivOfToUnitsEquiv_tmul]
      rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

section HarishChandraSpace

variable (π : HilbertRepresentation.{v, z} G)

local notation "π'" => π.comapEquiv e.symm
local notation "V" => harishChandraSpace R π.toFrechet
local notation "V'" => harishChandraSpace S (HilbertRepresentation.toFrechet π')

/-- Identify the Harish-Chandra space with the space of the transported representation. -/
def harishChandraSpaceEquivOfToUnitsEquivSymm : V ≃ₗ[ℂ] V' :=
  (S.harishChandraSpaceEquivOfToUnitsEquiv R e.symm
    (R.toUnits_on_symm S e he) π hD.symm).symm

local notation "E" => R.harishChandraSpaceEquivOfToUnitsEquivSymm S e he hD π

variable {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  (hHC : IsHarishChandraModuleOf R π.toFrechet ρ d)

include hHC in
private theorem harishChandraSpaceEquivOfToUnitsEquivSymm_intertwines :
    (∀ (k : R.maximalCompact) (x : V),
      E (ρ k x) = harishChandraKAction S (π').toFrechet (kEq k) (E x)) ∧
    (∀ (Y : R.complexLieAlgebra) (x : V),
      E (d Y x) = harishChandraLieAction S (π').toFrechet (j Y) (E x)) := by
  let he' := R.toUnits_on_symm S e he
  have hHC' := isHarishChandraModuleOf_harishChandra S (π').toFrechet
  constructor
  · intro k x
    apply (E).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have hk : S.maximalCompactEquivOfToUnitsEquiv e.symm R he' hD.symm (kEq k) = k :=
      Subtype.ext (e.symm_apply_apply (k : G))
    have h := S.harishChandraSpaceEquivOfToUnitsEquiv_compact R e.symm he' π hD.symm
      hHC' hHC (kEq k) (E x)
    rw [hk] at h
    exact (h.trans (congrArg (ρ k : V → V) ((E).symm_apply_apply x))).symm
  · intro Y x
    apply (E).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := S.harishChandraSpaceEquivOfToUnitsEquiv_lie R e.symm he' π hD.symm
      hHC' hHC (j Y) (E x)
    rw [R.complexLieAlgEquivOfToUnitsEquiv_symm_comp_apply S e he] at h
    exact (h.trans (congrArg (d Y : V → V) ((E).symm_apply_apply x))).symm

end HarishChandraSpace

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱
local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
local notation "φ" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱

include hD in
/-- Transport a limit of discrete series on connected groups by an equivalence
identifying the linear realizations and daggers. -/
theorem isLimitOfDiscreteSeries_toUnitsEquiv [ConnectedSpace G] [ConnectedSpace H]
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, z} G}
    (hδ : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) :
    S.IsLimitOfDiscreteSeries 𝔱' (φ lam) (φ '' Δ) (δ.comapEquiv e.symm) := by
  obtain ⟨h𝔱, hLam, hΔ, hDom, m, hm, hmDom, hmReg, mS, mB, μ, π, hπ, F, hFDim, hFIrr,
    χ, hχ, ρδ, dδ, ρπ, dπ, ρF, dF, hHCδ, hHCπ, hHCF, ⟨f, hf, hw, hr⟩, hImage⟩ := hδ
  let := mS
  let := mB
  let : MeasurableSpace S.zeroGroup := borel _
  let : BorelSpace S.zeroGroup := ⟨rfl⟩
  let hCartan := h𝔱.1
  have hmReg' := R.isRegularParameter_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hCartan hmReg
  have hπ' := R.isDiscreteSeriesOfParameter_toUnitsEquiv S e he π hD hπ
  rw [map_add] at hmReg' hπ'
  let δ' := δ.comapEquiv e.symm
  let π' := π.comapEquiv e.symm
  let F' := F.comapEquiv e.symm
  let Eδ := R.harishChandraSpaceEquivOfToUnitsEquivSymm S e he hD δ
  let Eπ := R.harishChandraSpaceEquivOfToUnitsEquivSymm S e he hD π
  let EF := R.harishChandraSpaceEquivOfToUnitsEquivSymm S e he hD F
  obtain ⟨hKδ', hdδ'⟩ := R.harishChandraSpaceEquivOfToUnitsEquivSymm_intertwines S e he hD δ hHCδ
  obtain ⟨hKπ', hdπ'⟩ := R.harishChandraSpaceEquivOfToUnitsEquivSymm_intertwines S e he hD π hHCπ
  obtain ⟨hKF', hdF'⟩ := R.harishChandraSpaceEquivOfToUnitsEquivSymm_intertwines S e he hD F hHCF
  refine ⟨R.isCompactCartan_subalgebraOfToUnitsEquiv S e he 𝔱 hD h𝔱,
    R.isHarishChandraParameter_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hCartan hLam,
    R.isPositiveSystem_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hΔ,
    R.isDominant_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hCartan hDom,
    φ m, R.isAnalyticallyIntegral_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hm,
    R.isDominant_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hCartan hmDom, hmReg',
    _, _, μ.map (R.zeroGroupEquivOfToUnitsEquiv S e), π', hπ', F', hFDim,
    (F.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr hFIrr,
    transportCentralCharacter j χ,
    R.isInfinitesimalCharacterOfParameter_toUnitsEquiv S e he 𝔱 hD h𝔱 hχ,
    _, _, _, _, _, _, isHarishChandraModuleOf_harishChandra S δ'.toFrechet,
    isHarishChandraModuleOf_harishChandra S π'.toFrechet,
    isHarishChandraModuleOf_harishChandra S F'.toFrechet, ?_, ?_⟩
  · refine ⟨EF f, fun hf' => hf (EF.injective (hf'.trans (map_zero EF).symm)), ?_, ?_⟩
    · intro X
      obtain ⟨Y, rfl⟩ := (b).surjective X
      change harishChandraLieAction S F'.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] (b Y).val) (EF f) =
        (-φ m (b Y)) • EF f
      rw [coe_subalgebraEquivOfToUnitsEquiv, ← complexLieAlgEquivOfToUnitsEquiv_tmul,
        cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, ← hdF', hw, map_smul]
    · rintro _ ⟨α, hα, rfl⟩ Y hY
      obtain ⟨Z, rfl⟩ := (j).surjective Y
      change j Z ∈ S.rootSpace 𝔱' (-(φ α)) at hY
      have hZ := (R.mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff S e he 𝔱 (-α) Z).mp
        (by rwa [map_neg])
      exact (hdF' Z f).symm.trans ((congrArg EF (hr α hα Z hZ)).trans (map_zero EF))
  · exact hImage.of_intertwines (kEq).toMulEquiv j Eδ Eπ EF hKδ' hKπ' hKF' hdδ' hdπ' hdF'

end Langlands.RealReductive.RealReductiveGroup
