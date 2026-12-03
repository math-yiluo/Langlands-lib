import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckePullback
import Langlands.Shimura.PEL.HarrisTaylorCMNormalRefinement
import Langlands.Shimura.LevelHeckeTraceRefinement

/-! # Pullbacks and normal-cover traces in the small-level Hecke action -/

noncomputable section

open CategoryTheory Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] {σ : AlgebraInvolution ℚ A}
  {R : Type} [CommRing R] {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hF : IsLevelTrivial F)

local notation "Gf" => σ.FiniteAdelicPoints
local notation "F₀" => F ⋙ Action.forget (ModuleCat.{0} R) Γ
local notation "π" => (towerAction F hF).V.representation
local notation "ordinary(" U ")" => inverseOpposite (U).obj
local notation "element(" b ")" => (MulOpposite.unop (b).hom.element)⁻¹

/-- In the tower representation a pullback along any transporter has the action of its
ordinary finite-adelic element. -/
theorem towerLeg_apply_transporter {W V : σ.SmallLevelCategory} (b : W ⟶ V) (x : (F.obj (op V)).V) :
    (ι (F₀) W).hom ((F.map b.op).hom.hom x) = π (element(b)) ((ι (F₀) V).hom x) := by
  change _ = (translate (F₀) (MulOpposite.op ((element(b))⁻¹))).hom ((ι (F₀) V).hom x)
  rw [inv_inv, MulOpposite.op_unop]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) (RestrictedLevelColimit.map_ι (F₀) b)

/-- At a level contained in the conjugate of the source level, the operator with the
transporter element is the transporter pullback. -/
theorem levelHeckeOperator_eq_pullback_of_transporter (hfix : TowerFixedVectorComparison F)
    {W V : σ.SmallLevelCategory} (b : W ⟶ V)
    (hW : (ordinary(W)).subgroup ≤ (conjLevel (element(b)) (ordinary(V))).subgroup) :
    levelHeckeOperator F hF hfix W V (element(b)) = (F.map b.op).hom.hom := by
  apply LinearMap.ext
  intro x
  apply (hfix W).1
  rw [towerLeg_apply_transporter F hF b, ← towerFixedLegEquiv_apply_coe F hF hfix W,
    towerFixedLegEquiv_levelHeckeOperator]
  rw [heckeOperator_eq_comp_translateFixed, LinearMap.comp_apply, heckeOperator_one_of_le π hW,
    translateFixed_apply_coe, towerFixedLegEquiv_apply_coe]

/-- The double-coset operator transported to the presheaf is computed by a trace and
a transporter pullback on any refinement of the intersection, with the index factor. -/
theorem levelHeckeOperator_trace_comp_refinement (hfix : TowerFixedVectorComparison F)
    {W V : σ.SmallLevelCategory} (U : σ.SmallLevelCategory) (b : W ⟶ V)
    (hW : (ordinary(W)).subgroup ≤ (heckeLevel (ordinary(U)) (ordinary(V)) (element(b))).subgroup) :
    (levelHeckeOperator F hF hfix U W 1).comp (F.map b.op).hom.hom =
      (ordinary(W)).subgroup.relIndex
          (heckeLevel (ordinary(U)) (ordinary(V)) (element(b))).subgroup •
        levelHeckeOperator F hF hfix U V (element(b)) := by
  have hWL : (ordinary(W)).subgroup ≤ (conjLevel (element(b)) (ordinary(V))).subgroup :=
    fun _ hx => mem_conjLevel.mpr (mem_heckeLevel.mp (hW hx)).2
  rw [← levelHeckeOperator_eq_pullback_of_transporter F hF hfix b hWL]
  apply LinearMap.ext
  intro x
  apply (towerFixedLegEquiv F hF hfix U).injective
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul,
    towerFixedLegEquiv_levelHeckeOperator] using
    LinearMap.congr_fun
      (heckeOperator_trace_comp_refinement π (ordinary(U)) (ordinary(V)) (element(b))
        (ordinary(W)) hW) (towerFixedLegEquiv F hF hfix V x)

/-- Every double coset admits a small refinement normal in the output level, with the
specified ordinary transporter to its input level. -/
theorem exists_normal_heckeRefinement (U V : σ.SmallLevelCategory) (g : Gf) :
    ∃ (W : σ.SmallLevelCategory) (_ : W.obj.subgroup ≤ U.obj.subgroup),
      (W.obj.subgroup.subgroupOf U.obj.subgroup).Normal ∧
      (ordinary(W)).subgroup ≤ (heckeLevel (ordinary(U)) (ordinary(V)) g).subgroup ∧
      ∃ b : W ⟶ V, element(b) = g := by
  let a := MulOpposite.op g⁻¹
  let V' := restrictedConj σ.LevelSufficientlySmall a V
  let hOpen := V'.obj.openSubgroup.isOpen
  let W₀ := U.obj.normalCoreIn V'.obj.subgroup hOpen
  have hWU : W₀.subgroup ≤ U.obj.subgroup := U.obj.normalCoreIn_le_self hOpen
  have hWV : W₀.subgroup ≤ V'.obj.subgroup := U.obj.normalCoreIn_le hOpen
  let W : σ.SmallLevelCategory := ⟨W₀, IsDownwardClosed.of_le hWU U.property⟩
  refine ⟨W, hWU, inferInstanceAs (W₀.subgroup.subgroupOf U.obj.subgroup).Normal, ?_, ?_⟩
  · intro x hx
    rw [mem_inverseOpposite] at hx
    refine mem_heckeLevel.mpr ⟨(mem_inverseOpposite U.obj x).mpr (hWU hx), ?_⟩
    exact (mem_inverseOpposite_restrictedConj g V x).mp
      ((mem_inverseOpposite V'.obj x).mpr (hWV hx))
  · let b := restrictedHom σ.LevelSufficientlySmall (K := W) (L := V') hWV ≫
      restrictedConjArrow σ.LevelSufficientlySmall a V
    refine ⟨b, ?_⟩
    have hb : b.hom.element = a := one_mul a
    rw [hb]
    exact inv_inv g

end Langlands.Shimura.SmallLevelGaloisTower

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra
open CompactOpenLevel RestrictedLevelColimit LevelHecke SmallLevelGaloisTower

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [Module.Finite ℚ A]
  (U V : SmallCMLevel D)

local notation "K" => inverseOpposite U.obj
local notation "J" => inverseOpposite V.obj
local notation "Q" => SmallCMResidualGroup D U V
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "eK" => inverseOppositeEquiv U.obj

/-- Inverse-unop identifies residual cosets in the opposite level with the ordinary
Hecke cosets for the identity element. -/
def smallCMResidualCosetsEquiv : Q ≃ HeckeCosets K J (1 : Gf) :=
  Quotient.congr (eK).toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change (↑(x⁻¹ * y) : Gfᵐᵒᵖ) ∈ V.obj.subgroup ↔
      ((eK x)⁻¹ * eK y : (K).subgroup).val ∈ (heckeLevel K J 1).subgroup
    rw [← map_inv, ← map_mul]
    simp only [mem_heckeLevel, inv_one, one_mul, mul_one, inverseOppositeEquiv_coe,
      mem_inverseOpposite, inv_inv, MulOpposite.op_unop, (x⁻¹ * y : U.obj.subgroup).2, true_and])

variable (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  {R : Type} [CommRing R] {Γ : Type} [Monoid Γ]
  (H : (SmallCMLevel D)ᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hH : IsLevelTrivial H)

local notation "H₀" => H ⋙ Action.forget (ModuleCat.{0} R) Γ
local notation "π" => (towerAction H hH).V.representation

/-- A normal-cover trace characterized by the deck sum equals the trace operator transported
from the tower. The ordinary level convention uses inverse-unop, so the deck sum is reindexed
by inversion of the residual group. -/
theorem eq_levelHeckeOperator_one_of_normalTrace
    [Fintype (SmallCMResidualGroup D U V)]
    (hfix : TowerFixedVectorComparison H) (T : (H.obj (op V)).V →ₗ[R] (H.obj (op U)).V)
    (hT : ∀ x, (H.map (smallCMInclusion D hVU).op).hom.hom (T x) =
      ∑ q : SmallCMResidualGroup D U V,
        (H.map (smallCMNormalInverseArrow D U V hVU q.out).op).hom.hom x) :
    T = levelHeckeOperator H hH hfix U V (1 : Gf) := by
  apply LinearMap.ext
  intro x
  apply (hfix U).1
  let e := (Equiv.inv Q).trans (smallCMResidualCosetsEquiv D U V)
  have he (q : Q) : e q = QuotientGroup.mk (eK (q.out⁻¹)) := by
    change smallCMResidualCosetsEquiv D U V q⁻¹ = _
    calc
      _ = smallCMResidualCosetsEquiv D U V (QuotientGroup.mk (q.out⁻¹)) := by
        rw [QuotientGroup.mk_inv, QuotientGroup.out_eq']
      _ = _ := rfl
  have hincl : (ι (H₀) V).hom ((H.map (smallCMInclusion D hVU).op).hom.hom (T x)) =
      (ι (H₀) U).hom (T x) := by
    have h := towerLeg_apply_transporter H hH (smallCMInclusion D hVU) (T x)
    change _ = π ((MulOpposite.unop (1 : Gfᵐᵒᵖ))⁻¹) ((ι (H₀) U).hom (T x)) at h
    simpa only [MulOpposite.unop_one, inv_one, map_one, Module.End.one_apply] using h
  rw [← hincl, hT, map_sum, ← towerFixedLegEquiv_apply_coe H hH hfix U,
    towerFixedLegEquiv_levelHeckeOperator, heckeOperator_apply]
  refine Fintype.sum_equiv e _ _ fun q => ?_
  rw [he, cosetTerm_mk, mul_one, towerFixedLegEquiv_apply_coe]
  exact towerLeg_apply_transporter H hH (smallCMNormalInverseArrow D U V hVU q.out) x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
