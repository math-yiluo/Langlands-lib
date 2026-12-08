import Langlands.Shimura.PEL.HarrisKottwitzProductRepresentation
import Langlands.Shimura.PEL.HarrisTaylorCMPrimeMonodromyLevel
import Langlands.Shimura.SplitLevelSubgroups

/-! # Tame coefficient levels with a fixed hyperspecial factor -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.CompactOpenLevel
open _root_.CategoryTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable [Module.Finite ℚ A]
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (U : SmallTameLevel D p) (m : ℕ) (hm : m ≠ 0) (k : ℕ)

local notation "split" => cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
local notation "productLevel" => Kp.smallProductLevelFunctor
local notation "V" => cmHarrisCoefficientLevel D ρ ℓ.1 ((productLevel).obj U) m hm k

/-- The factor over `p` belongs to every coefficient level at a prime away from `p`. -/
theorem factorHom_mem_cmHarrisCoefficientLevel
    {a : (D.rationalInvolution.DividingPoints p)ᵐᵒᵖ} (ha : a ∈ Kp.dividingLevel.subgroup) :
    factorHom split a ∈ (V).obj.subgroup := by
  apply mem_cmHarrisCoefficientLevel_of_pointsMap_eq_one
  · exact factorHom_mem_transport_symm_prod split U.obj ha
  · exact DefiniteForms.finiteLocalMap_factorHom D.rationalInvolution (Fact.out : p.Prime).ne_zero
      ℓ a.unop

private theorem cmHarrisTameCoefficientProjection_le :
    (awayProjectionLevel split (V).obj).subgroup ≤ U.obj.subgroup := by
  rintro _ ⟨g, hg, rfl⟩
  exact (mem_transport_symm_prod (e := split)).mp
    (cmHarrisCoefficientLevel_le D ρ ℓ.1 ((productLevel).obj U) m hm k hg) |>.2

/-- The tame factor of a Harris coefficient level at a prime other than `p`. -/
def cmHarrisTameCoefficientLevel : SmallTameLevel D p :=
  ⟨awayProjectionLevel split (V).obj, U.property.mono
    (cmHarrisTameCoefficientProjection_le Kp ρ ℓ U m hm k)⟩

/-- The tame coefficient level is a sublevel of the original tame level. -/
theorem cmHarrisTameCoefficientLevel_le :
    (cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k).obj.subgroup ≤ U.obj.subgroup :=
  cmHarrisTameCoefficientProjection_le Kp ρ ℓ U m hm k

/-- Taking the product of the tame coefficient level with the fixed hyperspecial
factor recovers the actual rational coefficient level. -/
theorem cmHarrisTameCoefficientLevel_product :
    (productLevel).obj (cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k) = V := by
  apply ObjectProperty.FullSubcategory.ext
  exact (eq_transport_prod_awayProjectionLevel split
    (cmHarrisCoefficientLevel_le D ρ ℓ.1 ((productLevel).obj U) m hm k)
    (fun _ => factorHom_mem_cmHarrisCoefficientLevel Kp ρ ℓ U m hm k)).symm

/-- The tame coefficient level is normal in the original tame level. -/
theorem cmHarrisTameCoefficientLevel_normal :
    (((cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k).obj.subgroup).subgroupOf U.obj.subgroup).Normal := by
  apply (normal_subgroupOf_transport_prod_iff split Kp.dividingLevel U.obj _).mp
  change (((productLevel).obj (cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k)).obj.subgroup.subgroupOf
    ((productLevel).obj U).obj.subgroup).Normal
  rw [cmHarrisTameCoefficientLevel_product]
  infer_instance

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
