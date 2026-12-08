import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzTameDeck
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower
import Langlands.Shimura.PEL.HarrisTaylorCMScaledLevels
import Langlands.Shimura.CompactOpenNormalRefinement
import Langlands.Shimura.ProductLevelHecke

/-! # Tame normal refinements of the Hecke intersection -/

noncomputable section

open NumberField _root_.CategoryTheory
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.CompactOpenLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {p : ℕ} [Fact p.Prime] (U : SmallTameLevel D p) (g : TameGroup D p)

/-- The tame Hecke intersection, viewed as a sufficiently small level. -/
def cmSmallTameHeckeLevel : SmallTameLevel D p :=
  ⟨heckeLevel U.obj U.obj g, TameLevelSufficientlySmall.mono U.property (fun _ hx => hx.1)⟩

local notation "W" => cmSmallTameHeckeLevel U g

/-- Choose an open refinement of the Hecke intersection normal in the base level. -/
def cmSmallTameHeckeRefinement : SmallTameLevel D p :=
  let V := normalRefinement U.obj (W).obj
  ⟨V.level, TameLevelSufficientlySmall.mono U.property V.le_coarse⟩

local notation "V" => cmSmallTameHeckeRefinement U g

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Fact p.Prime] in
theorem cmSmallTameHeckeRefinement_le :
    (V).obj.subgroup ≤ (W).obj.subgroup :=
  (normalRefinement U.obj (W).obj).le_fine

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Fact p.Prime] in
theorem cmSmallTameHeckeRefinement_le_base :
    (V).obj.subgroup ≤ U.obj.subgroup :=
  (normalRefinement U.obj (W).obj).le_coarse

instance cmSmallTameHeckeRefinement_normal_base :
    ((V).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  (normalRefinement U.obj (W).obj).normal_coarse

instance cmSmallTameHeckeRefinement_normal :
    ((V).obj.subgroup.subgroupOf (W).obj.subgroup).Normal :=
  (normalRefinement U.obj (W).obj).normal_fine (fun _ hx => hx.1)

/-- The forgetting leg at the Hecke intersection. -/
def cmSmallTameHeckeLeft : W ⟶ U :=
  ObjectProperty.homMk (heckeLeft U.obj U.obj g)

/-- The transporter leg at the Hecke intersection. -/
def cmSmallTameHeckeRight : W ⟶ U :=
  ObjectProperty.homMk (heckeRight U.obj U.obj g)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Fact p.Prime] in
/-- The forgetting leg at the normal refinement factors through the intersection. -/
theorem cmSmallTameHeckeRefinement_left :
    cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g) ≫ cmSmallTameHeckeLeft U g =
      cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g) := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact one_mul 1

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} (Kp : PrimeLocalHyperspecialLevel D C p Dat)

local notation "wide" => Kp.smallProductLevelFunctor
local notation "split" => cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
local notation "b" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g) ≫
  cmSmallTameHeckeRight U g

omit [IsCMField F] in
/-- The Hecke intersection at the product level has the same hyperspecial factor. -/
theorem cmSmallTameHeckeLevel_product :
    ((wide).obj W).obj = heckeLevel ((wide).obj U).obj ((wide).obj U).obj ((wide).map b).hom.element := by
  let K := Kp.dividingLevel
  have hg : ((wide).map b).hom.element = (split).symm (1, g) := by
    change (split).symm (1, 1 * g) = _
    rw [one_mul]
  change transport (split).symm (prod K (heckeLevel U.obj U.obj g)) =
    heckeLevel (transport (split).symm (prod K U.obj)) (transport (split).symm (prod K U.obj)) _
  rw [hg, ← transport_heckeLevel]
  congr 1
  apply CompactOpenLevel.ext
  apply OpenSubgroup.ext
  intro x
  change x ∈ (prod K (heckeLevel U.obj U.obj g)).subgroup ↔
    x ∈ (heckeLevel (prod K U.obj) (prod K U.obj) (1, g)).subgroup
  rw [mem_prod, Langlands.Shimura.LevelHecke.mem_heckeLevel_prod]
  simp only [Langlands.Shimura.LevelHecke.mem_heckeLevel, inv_one, one_mul, mul_one, and_self]

omit [IsCMField F] in
/-- The ordinary Hecke intersection for the product transporter is the ordinary
level attached to the tame intersection. -/
theorem cmSmallTameHeckeLevel_product_ordinary :
    inverseOpposite ((wide).obj W).obj =
      heckeLevel (inverseOpposite ((wide).obj U).obj) (inverseOpposite ((wide).obj U).obj)
        (smallCMArrowElement D ((wide).map b)) := by
  let e := (inverseOppositeContinuousEquiv
    (G := D.rationalInvolution.FiniteAdelicPoints)).symm
  change transport e _ = heckeLevel (transport e _) (transport e _) (e ((wide).map b).hom.element)
  rw [cmSmallTameHeckeLevel_product U g Kp, transport_heckeLevel]

omit [IsCMField F] in
/-- The residual-group cardinal of the cover of the Hecke intersection is the
index dividing the normal-refinement trace in the ordinary Hecke convention. -/
theorem cmSmallTameHeckeRefinement_card
    [Fintype (SmallCMResidualGroup D ((wide).obj W) ((wide).obj V))] :
    Fintype.card (SmallCMResidualGroup D ((wide).obj W) ((wide).obj V)) =
      (inverseOpposite ((wide).obj V).obj).subgroup.relIndex
        (heckeLevel (inverseOpposite ((wide).obj U).obj) (inverseOpposite ((wide).obj U).obj)
          (smallCMArrowElement D ((wide).map b))).subgroup := by
  rw [← cmSmallTameHeckeLevel_product_ordinary U g Kp, ← Nat.card_eq_fintype_card]
  let e := inverseOppositeContinuousEquiv (G := D.rationalInvolution.FiniteAdelicPoints)
  change (((wide).obj V).obj.subgroup).relIndex ((wide).obj W).obj.subgroup = _
  rw [← map_inverseOpposite_subgroup ((wide).obj V).obj,
    ← map_inverseOpposite_subgroup ((wide).obj W).obj]
  exact Subgroup.relIndex_map_map_of_injective _ _ e.injective

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
