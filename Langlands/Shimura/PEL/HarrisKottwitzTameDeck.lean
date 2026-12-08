import Langlands.Shimura.PEL.HarrisKottwitzProductRepresentation
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions
import Langlands.Shimura.SplitLevelSubgroups

/-! # Tame arrows inducing the full deck transformations -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.CompactOpenLevel
open _root_.CategoryTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F]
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
variable {U V : SmallTameLevel D p} (hVU : V.obj.subgroup ≤ U.obj.subgroup)

set_option hygiene false in
local notation "split" => cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
set_option hygiene false in
local notation "wide" => Kp.smallProductLevelFunctor

/-- The tame inclusion gives the ordinary forgetting map at the product levels. -/
def cmSmallTameInclusion : V ⟶ U := ObjectProperty.homMk (inclusion hVU)

include hVU in
/-- Comparison of the full product subgroups. -/
theorem smallProductLevel_le : ((wide).obj V).obj.subgroup ≤ ((wide).obj U).obj.subgroup :=
  transport_prod_le_of_le split Kp.dividingLevel hVU

/-- The inclusion arrow retains its identity transporter element after taking the product. -/
theorem cmSmallTameInclusion_product :
    (wide).map (cmSmallTameInclusion hVU) = smallCMInclusion D (smallProductLevel_le Kp hVU) := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change (split).symm (1, 1) = 1
  exact map_one (split).symm

/-- Relative normality of a tame inclusion gives relative normality at the product levels. -/
theorem smallProductLevel_normal [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] :
    (((wide).obj V).obj.subgroup.subgroupOf ((wide).obj U).obj.subgroup).Normal :=
  (normal_subgroupOf_transport_prod_iff split Kp.dividingLevel U.obj V.obj).mpr inferInstance

variable [hNormal : (((wide).obj V).obj.subgroup.subgroupOf ((wide).obj U).obj.subgroup).Normal]

/-- The tame deck arrow representing a full deck element is inverse translation
by its tame component. -/
def cmSmallTameNormalInverseArrow (g : ((wide).obj U).obj.subgroup) : V ⟶ V :=
  letI : (V.obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
    (normal_subgroupOf_transport_prod_iff split Kp.dividingLevel U.obj V.obj).mp hNormal
  ObjectProperty.homMk (normalInverseArrow U.obj V.obj hVU
    ⟨((split) g).2, ((mem_transport_symm_prod (e := split)).mp g.property).2⟩)

/-- A tower which kills its internal level translations sees the full deck element
and its tame arrow as the same morphism at the fine product level. -/
theorem cmSmallTameNormalInverseArrow_map_eq {M : Type*} [Category M]
    (R : SmallCMLevel D ⥤ M)
    (hR : ∀ {Y : SmallCMLevel D} (f : Y ⟶ Y), f.hom.element ∈ Y.obj.subgroup → R.map f = 𝟙 _)
    (g : ((wide).obj U).obj.subgroup) :
    R.map ((wide).map (cmSmallTameNormalInverseArrow Kp hVU g)) =
      R.map (smallCMNormalInverseArrow D ((wide).obj U) ((wide).obj V) (smallProductLevel_le Kp hVU) g) := by
  let x := ((split) g).1
  have hx : x ∈ Kp.dividingLevel.subgroup :=
    ((mem_transport_symm_prod (e := split)).mp g.property).1
  let g₀ : ((wide).obj U).obj.subgroup :=
    ⟨factorHom split x, factorHom_mem_transport_symm_prod split U.obj hx⟩
  let f₀ := smallCMNormalInverseArrow D ((wide).obj U) ((wide).obj V) (smallProductLevel_le Kp hVU) g₀
  let f := (wide).map (cmSmallTameNormalInverseArrow Kp hVU g)
  have h₀ : f₀.hom.element ∈ ((wide).obj V).obj.subgroup :=
    ((wide).obj V).obj.subgroup.inv_mem (factorHom_mem_transport_symm_prod split V.obj hx)
  have hcomp : f₀ ≫ f =
      smallCMNormalInverseArrow D ((wide).obj U) ((wide).obj V) (smallProductLevel_le Kp hVU) g := by
    apply ObjectProperty.hom_ext
    apply CompactOpenLevel.Arrow.ext
    change (factorHom split x)⁻¹ * (split).symm (1, ((split) g).2⁻¹) = (g : _)⁻¹
    apply (split).injective
    simp [map_mul, map_inv, factorHom_apply, x]
    rfl
  change R.map f = _
  rw [← hcomp, Functor.map_comp, hR f₀ h₀, Category.id_comp]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
