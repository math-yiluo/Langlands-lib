import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.CartanFullLevi
import Langlands.Representation.RealReductive.CartanLeviRoots

/-! # The roots of the attaching Cartan in the full Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup
open Langlands.Algebra.LieCentralRadical (baseChangeHom baseChangeHom_tmul)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "L" => P.leviGroup
local notation "L₀" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥

/-- View a vector of the Levi Cartan in the ambient Cartan. -/
def leviCartanInclusion : B →ₗ[ℝ] 𝔥 where
  toFun X := ⟨P.leviLieInclusion X, X.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- The two realizations of the attaching Cartan have the same ambient vectors. -/
def leviCartanEquiv : B ≃ₗ[ℝ] 𝔥 :=
  LinearEquiv.ofBijective P.leviCartanInclusion
    ⟨fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun X : 𝔥 => ((X : R.lieAlgebra) : 𝔸)) h)),
      fun X => ⟨P.toLeviCartan h𝔥 hSplit X, rfl⟩⟩

@[simp] theorem leviCartanEquiv_apply (X : B) :
    P.leviCartanEquiv h𝔥 hSplit X = P.leviCartanInclusion X := rfl

@[simp] theorem leviCartanEquiv_symm_apply (X : 𝔥) :
    (P.leviCartanEquiv h𝔥 hSplit).symm X = P.toLeviCartan h𝔥 hSplit X :=
  (P.leviCartanEquiv h𝔥 hSplit).symm_apply_eq.mpr rfl

private def leviComplexInclusion : (L).complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  baseChangeHom (K := ℂ) P.leviLieInclusion

private theorem leviComplexInclusion_injective : Function.Injective P.leviComplexInclusion := by
  have h : Function.Injective P.leviLieInclusion.toLinearMap := fun _ _ he =>
    Subtype.ext (congrArg (fun X : R.lieAlgebra => (X : 𝔸)) he)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) _ h

private def zeroLeviFullLieInclusion : (L₀).lieAlgebra →ₗ⁅ℝ⁆ (L).lieAlgebra where
  toFun X := ⟨X, (L).mem_lieAlgebra.mpr fun t => by
    obtain ⟨m, hm⟩ := (L₀).mem_lieAlgebra.mp X.2 t
    exact ⟨(P.leviZeroGroupEquiv.symm m : (L).zeroGroup), hm⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' := Subtype.ext rfl

variable (hLie : ZeroLeviLieAlgebraStatement.{u, v})

private theorem leviComplexInclusion_comp_zeroLeviFullLieInclusion
    (W : (L₀).complexLieAlgebra) :
    P.leviComplexInclusion (baseChangeHom (K := ℂ) P.zeroLeviFullLieInclusion W) =
      P.zeroLeviComplexInclusion hLie W := by
  induction W using TensorProduct.inductionOn with
  | tmul a X =>
    rw [leviComplexInclusion, baseChangeHom_tmul, baseChangeHom_tmul, zeroLeviComplexInclusion_tmul]
    congr 1
    exact Subtype.ext (P.coe_zeroLeviLieInclusion hLie X).symm
  | add X Y hX hY => simp only [map_add, hX, hY]

include h𝔥 hSplit in
private theorem leviComplexInclusion_mem_cartanRootSpace_iff (α : 𝔥 →ₗ[ℝ] ℂ)
    (V : (L).complexLieAlgebra) :
    P.leviComplexInclusion V ∈ R.cartanRootSpace 𝔥 α ↔
      V ∈ (L).cartanRootSpace B (α.comp P.leviCartanInclusion) := by
  rw [R.mem_cartanRootSpace, (L).mem_cartanRootSpace]
  constructor
  · intro h X
    apply P.leviComplexInclusion_injective
    rw [LieHom.map_lie, leviComplexInclusion, baseChangeHom_tmul, map_smul]
    exact h (P.leviCartanInclusion X)
  · intro h X
    let X' := P.toLeviCartan h𝔥 hSplit X
    have he := congrArg P.leviComplexInclusion (h X')
    rw [LieHom.map_lie, leviComplexInclusion, baseChangeHom_tmul, map_smul] at he
    exact he

include h𝔥 hSplit hLie in
/-- The full Levi roots are precisely the imaginary roots of the attaching Cartan,
viewed under the Cartan identification. -/
theorem isFullLeviCartanRoot_iff (α : 𝔥 →ₗ[ℝ] ℂ) :
    (L).IsCartanRoot B (α.comp P.leviCartanInclusion) ↔ R.IsImaginaryCartanRoot 𝔥 α := by
  have hroot := P.leviComplexInclusion_mem_cartanRootSpace_iff h𝔥 hSplit α
  constructor
  · intro h
    obtain ⟨V, hV, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
    have hα : R.IsCartanRoot 𝔥 α := by
      refine ⟨fun he => h.1 (by rw [he, LinearMap.zero_comp]), ?_⟩
      rw [Submodule.ne_bot_iff]
      exact ⟨_, (hroot V).mpr hV, fun he =>
        hV0 (P.leviComplexInclusion_injective (he.trans (map_zero _).symm))⟩
    refine ⟨hα, fun X => ?_⟩
    obtain ⟨K, A, hK, hA, rfl⟩ := exists_cartan_compact_add_split h𝔥 X
    have hl := P.leviCartan_isElliptic h𝔥 hSplit
    have hk := (L).cartanRoot_re_eq_zero_of_mem_realKAlgebra hl.1 h
      (P.toLeviCartan h𝔥 hSplit K) (by exact hK)
    have ha := (L).root_apply_eq_zero_of_mem_center h (P.toLeviCartan h𝔥 hSplit A)
      ((P.mem_leviGroup_lieSplitComponent.mpr (by
        rw [hSplit]
        exact Submodule.mem_map.mpr ⟨A, ⟨A.2, hA⟩, rfl⟩)).2)
    change (α K).re = 0 at hk
    change α A = 0 at ha
    rw [map_add, ha, add_zero, hk]
  · intro h
    refine ⟨fun he => h.1.1 (LinearMap.ext fun X => ?_), ?_⟩
    · exact DFunLike.congr_fun he (P.toLeviCartan h𝔥 hSplit X)
    · obtain ⟨V, hV, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1.2
      obtain ⟨W, hW⟩ := P.exists_zeroLeviComplexInclusion_eq hLie h𝔥 hSplit h hV
      let U := baseChangeHom (K := ℂ) P.zeroLeviFullLieInclusion W
      have hU : P.leviComplexInclusion U = V :=
        (P.leviComplexInclusion_comp_zeroLeviFullLieInclusion hLie W).trans hW
      rw [Submodule.ne_bot_iff]
      refine ⟨U, (hroot U).mp (hU.symm ▸ hV), fun he => hV0 ?_⟩
      rw [← hU, he, map_zero]

open Classical

/-- Restrict the positive imaginary roots to the full Levi Cartan. -/
def fullLeviPositiveSystem (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) : Finset (B →ₗ[ℝ] ℂ) :=
  (Φ.filter (R.IsImaginaryCartanRoot 𝔥)).image (fun α => α.comp P.leviCartanInclusion)

include h𝔥 hSplit in
theorem mem_fullLeviPositiveSystem_iff (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (α : 𝔥 →ₗ[ℝ] ℂ) :
    α.comp P.leviCartanInclusion ∈ P.fullLeviPositiveSystem Φ ↔
      α ∈ Φ.filter (R.IsImaginaryCartanRoot 𝔥) := by
  rw [fullLeviPositiveSystem, Finset.mem_image]
  constructor
  · rintro ⟨β, hβ, he⟩
    have h : β = α := LinearMap.ext fun X => DFunLike.congr_fun he (P.toLeviCartan h𝔥 hSplit X)
    rwa [h] at hβ
  · exact fun h => ⟨α, h, rfl⟩

include h𝔥 hSplit hLie in
theorem fullLeviPositiveSystem_isCartanPositiveSystem {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) :
    (L).IsCartanPositiveSystem B (P.fullLeviPositiveSystem Φ) := by
  let e := P.leviCartanEquiv h𝔥 hSplit
  have he (β : B →ₗ[ℝ] ℂ) : (β.comp e.symm.toLinearMap).comp P.leviCartanInclusion = β :=
    LinearMap.ext fun X => congrArg β (e.symm_apply_apply X)
  have hm (β : B →ₗ[ℝ] ℂ) :
      β ∈ P.fullLeviPositiveSystem Φ ↔ β.comp e.symm.toLinearMap ∈ Φ ∧ (L).IsCartanRoot B β := by
    conv_lhs => rw [← he β]
    rw [P.mem_fullLeviPositiveSystem_iff h𝔥 hSplit, Finset.mem_filter,
      ← P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie, he]
  refine ⟨fun β => ?_, fun β hβ hn => ?_, fun β hβ γ hγ hsum => ?_⟩
  · constructor
    · intro hβ
      have h := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie _).mp ((he β).symm ▸ hβ)
      rcases (hΦ.1 _).mp h.1 with hpos | hneg
      · exact Or.inl ((hm β).mpr ⟨hpos, hβ⟩)
      · have hn := (hΦ.isImaginaryCartanRoot_neg_iff hneg).mp (by simpa only [neg_neg] using h)
        have hroot := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie _).mpr hn
        exact Or.inr ((hm (-β)).mpr ⟨hneg, by rwa [LinearMap.neg_comp, he] at hroot⟩)
    · rintro (hβ | hn)
      · exact ((hm β).mp hβ).2
      · have h := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie _).mp ((he (-β)).symm ▸ ((hm (-β)).mp hn).2)
        have hn' := (hm (-β)).mp hn
        have hi := (hΦ.isImaginaryCartanRoot_neg_iff hn'.1).mpr h
        have hroot := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie _).mpr hi
        simpa only [LinearMap.neg_comp, neg_neg, he] using hroot
  · exact hΦ.2.1 _ ((hm β).mp hβ).1 ((hm (-β)).mp hn).1
  · have h := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie _).mp ((he (β + γ)).symm ▸ hsum)
    exact (hm (β + γ)).mpr ⟨hΦ.2.2 _ ((hm β).mp hβ).1 _ ((hm γ).mp hγ).1 h.1, hsum⟩

private theorem leviComplexInclusion_adjoint (g : P.leviSubgroup) (V : (L).complexLieAlgebra) :
    P.leviComplexInclusion ((L).complexAdjoint g V) =
      R.complexAdjoint (g : G) (P.leviComplexInclusion V) := by
  induction V using TensorProduct.inductionOn with
  | tmul a X =>
    simp only [complexAdjoint_tmul, leviComplexInclusion, baseChangeHom_tmul]
    congr 1
  | add X Y hX hY => simp only [map_add, hX, hY]

include h𝔥 hSplit hLie in
theorem fullLeviCartanRootCharacter_eq {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (b : (L).cartanSubgroup B)
    (a : R.cartanSubgroup 𝔥) (ha : (b : G) = (a : G)) :
    (L).cartanRootCharacter B (α.comp P.leviCartanInclusion) b = R.cartanRootCharacter 𝔥 α a := by
  have hr := (P.isFullLeviCartanRoot_iff h𝔥 hSplit hLie α).mpr hα
  obtain ⟨V, hV, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2
  have hVr := (P.leviComplexInclusion_mem_cartanRootSpace_iff h𝔥 hSplit α V).mpr hV
  have hb := complexAdjoint_eq_rootCharacter_smul (P.leviCartan_isElliptic h𝔥 hSplit).1 hr b hV
  have ha' := complexAdjoint_eq_rootCharacter_smul h𝔥 hα.1 a hVr
  have he := congrArg P.leviComplexInclusion hb
  rw [P.leviComplexInclusion_adjoint, ha, ha', map_smul] at he
  have hn : P.leviComplexInclusion V ≠ 0 :=
    fun h => hV0 (P.leviComplexInclusion_injective (h.trans (map_zero _).symm))
  exact Units.ext (smul_left_injective ℂ hn he.symm)

include h𝔥 hSplit hLie in
/-- The two Levi root systems give the same product of root character factors
on their identified Cartan subgroups. -/
theorem leviCartanRootCharacter_prod_eq {U : Type*} [CommMonoid U] (f : ℂˣ → U)
    (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (b : (L).cartanSubgroup B) :
    (∏ β ∈ P.fullLeviPositiveSystem Φ, f ((L).cartanRootCharacter B β b)) =
      ∏ β ∈ P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ, f
        ((L₀).cartanRootCharacter (P.zeroLeviCartan hLie 𝔥) β (P.leviCartanGroupEquiv h𝔥 hSplit hLie b)) := by
  obtain ⟨e, he⟩ := P.exists_zeroLeviCartanGroup_equiv hLie h𝔥 hSplit
  let b₀ := P.leviCartanGroupEquiv h𝔥 hSplit hLie b
  let a := Subgroup.inclusion inf_le_left (e b₀)
  have ha : (b : G) = (a : G) := he b₀
  rw [P.zeroLeviCartanRootCharacter_prod_eq hLie h𝔥 hSplit f Φ b₀ a (he b₀)]
  have hinj : Function.Injective (fun α : 𝔥 →ₗ[ℝ] ℂ => α.comp P.leviCartanInclusion) :=
    fun _ _ hab => LinearMap.ext fun X => DFunLike.congr_fun hab (P.toLeviCartan h𝔥 hSplit X)
  rw [fullLeviPositiveSystem, Finset.prod_image hinj.injOn]
  exact Finset.prod_congr rfl fun α hα =>
    congrArg f (P.fullLeviCartanRootCharacter_eq h𝔥 hSplit hLie (Finset.mem_filter.mp hα).2 b a ha)

end Langlands.RealReductive.ParabolicPair
