import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeRefinement
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaLevel

/-! # Common frame levels for tame Hecke transport -/

noncomputable section

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CompactOpenLevel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Hecke

variable (U₁ U₂ : CompactOpenLevel G) (g : G)

/-- The left map of subgroups for a Hecke intersection is inclusion. -/
def heckeLeftSubgroupHom : (heckeLevel U₁ U₂ g).subgroup →* U₁.subgroup :=
  Subgroup.inclusion fun _ hk => hk.1

/-- The right map of subgroups for a Hecke intersection is conjugation by `g⁻¹`. -/
def heckeRightSubgroupHom : (heckeLevel U₁ U₂ g).subgroup →* U₂.subgroup :=
  ((MulAut.conj g⁻¹).toMonoidHom.comp (heckeLevel U₁ U₂ g).subgroup.subtype).codRestrict
    U₂.subgroup fun k => k.property.2

end Hecke

section Refinement

variable {U₁ U₂ V₁ V₂ : CompactOpenLevel G} (g : G)

local notation "W" => heckeLevel U₁ U₂ g
local notation "V" => heckeLevel V₁ V₂ g
local notation "N₁" => V₁.subgroup.subgroupOf U₁.subgroup
local notation "N₂" => V₂.subgroup.subgroupOf U₂.subgroup
local notation "N" => (V).subgroup.subgroupOf (W).subgroup

theorem heckeLevel_le (h₁ : V₁.subgroup ≤ U₁.subgroup) (h₂ : V₂.subgroup ≤ U₂.subgroup) :
    (V).subgroup ≤ (W).subgroup :=
  fun _ hk => ⟨h₁ hk.1, h₂ hk.2⟩

private theorem heckeLevel_subgroupOf :
    N = (N₁).comap (heckeLeftSubgroupHom U₁ U₂ g) ⊓ (N₂).comap (heckeRightSubgroupHom U₁ U₂ g) := by
  ext k
  rfl

variable [hN₁ : (V₁.subgroup.subgroupOf U₁.subgroup).Normal]
variable [hN₂ : (V₂.subgroup.subgroupOf U₂.subgroup).Normal]

/-- The intersection of the two finer levels is normal in the coarse Hecke level. -/
instance heckeLevel_normal : Subgroup.Normal N := by
  rw [heckeLevel_subgroupOf]
  infer_instance

/-- The forgetting leg induces a map on the groups acting on the frame covers. -/
def heckeLeftQuotientHom : (W).subgroup ⧸ N →* U₁.subgroup ⧸ N₁ :=
  QuotientGroup.map N N₁ (heckeLeftSubgroupHom U₁ U₂ g) fun _ hk => hk.1

/-- The transporter leg induces a map on the groups acting on the frame covers. -/
def heckeRightQuotientHom : (W).subgroup ⧸ N →* U₂.subgroup ⧸ N₂ :=
  QuotientGroup.map N N₂ (heckeRightSubgroupHom U₁ U₂ g) fun _ hk => hk.2

@[simp] theorem heckeLeftQuotientHom_mk (k : (W).subgroup) :
    heckeLeftQuotientHom (V₁ := V₁) (V₂ := V₂) g (QuotientGroup.mk k) =
      QuotientGroup.mk (heckeLeftSubgroupHom U₁ U₂ g k) := rfl

@[simp] theorem heckeRightQuotientHom_mk (k : (W).subgroup) :
    heckeRightQuotientHom (V₁ := V₁) (V₂ := V₂) g (QuotientGroup.mk k) =
      QuotientGroup.mk (heckeRightSubgroupHom U₁ U₂ g k) := rfl

variable (h₁ : V₁.subgroup ≤ U₁.subgroup) (h₂ : V₂.subgroup ≤ U₂.subgroup)

omit hN₁ hN₂ in
/-- The two forgetting arrows commute with passage to the finer levels. -/
theorem heckeLeft_refinement :
    heckeLeft V₁ V₂ g ≫ inclusion h₁ = inclusion (heckeLevel_le g h₁ h₂) ≫ heckeLeft U₁ U₂ g := by
  apply Arrow.ext
  rfl

omit hN₁ hN₂ in
/-- The transporter arrows commute with passage to the finer levels. -/
theorem heckeRight_refinement :
    heckeRight V₁ V₂ g ≫ inclusion h₂ =
      inclusion (heckeLevel_le g h₁ h₂) ≫ heckeRight U₁ U₂ g := by
  apply Arrow.ext
  exact (mul_one g).trans (one_mul g).symm

/-- The left leg intertwines the inverse-translation arrows for corresponding classes. -/
theorem heckeLeft_normalInverseArrow (k : (W).subgroup) :
    normalInverseArrow W V (heckeLevel_le g h₁ h₂) k ≫ heckeLeft V₁ V₂ g =
      heckeLeft V₁ V₂ g ≫ normalInverseArrow U₁ V₁ h₁ (heckeLeftSubgroupHom U₁ U₂ g k) := by
  apply Arrow.ext
  change k.1⁻¹ * 1 = 1 * k.1⁻¹
  simp

/-- The right leg intertwines the inverse-translation arrows via conjugation. -/
theorem heckeRight_normalInverseArrow (k : (W).subgroup) :
    normalInverseArrow W V (heckeLevel_le g h₁ h₂) k ≫ heckeRight V₁ V₂ g =
      heckeRight V₁ V₂ g ≫ normalInverseArrow U₂ V₂ h₂ (heckeRightSubgroupHom U₁ U₂ g k) := by
  apply Arrow.ext
  change k.1⁻¹ * g = g * (g⁻¹ * k.1 * (g⁻¹)⁻¹)⁻¹
  simp [mul_inv_rev, mul_assoc]

end Refinement

end Langlands.Shimura.CompactOpenLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open CompactOpenLevel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1) (g : TameGroup D p)

/-- The common tame frame level at coefficient index `r`, formed with the
single-place congruence level at exponent `r+1`. -/
def cmHarrisPointCountHeckeFrameLevel (r : ℕᵒᵖ) : SmallTameLevel D p :=
  cmSmallTameHeckeLevel (cmHarrisTameLambdaLevel Kp U ρ ℓ lam (r.unop + 1)) g

omit [IsCMField F] in
theorem cmHarrisPointCountHeckeFrameLevel_le (r : ℕᵒᵖ) :
    (cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r).obj.subgroup ≤
      (cmSmallTameHeckeLevel U g).obj.subgroup :=
  heckeLevel_le g (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (r.unop + 1))
    (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (r.unop + 1))

instance cmHarrisPointCountHeckeFrameLevel_normal (r : ℕᵒᵖ) :
    ((cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r).obj.subgroup.subgroupOf
      (cmSmallTameHeckeLevel U g).obj.subgroup).Normal :=
  heckeLevel_normal g

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
