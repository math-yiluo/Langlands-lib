import Langlands.AlgebraicGeometry.AffineDeRhamTotalPullback
import Langlands.AlgebraicGeometry.AffineDeRhamTotalComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChernH2
import Langlands.AlgebraicGeometry.AffineDeRhamFramePullback

/-! # Pullback of degree-two classes and of the first Chern class -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens V (α j))

section Coordinates

/-- In form degree two the homogeneous pullback is the pullback of two-forms. -/
lemma pullExteriorCochain_two (p : ℕ) (z : Cochains V (exteriorForms g 2) p) :
    cochainMap U (exteriorFormsTwoIso f).hom p (pullExteriorCochain a ha α hα p 2 z) =
      pullTwoForms a ha α hα p (cochainMap V (exteriorFormsTwoIso g).hom p z) := by
  funext σ
  exact DFunLike.congr_fun (RelativeForms.mapExterior_two (tupleAlgHomOver a ha α hα σ)) (z (α ∘ σ))

/-- The pullback of explicit degree-two cochains, componentwise. -/
abbrev pullTwoCochain : C2 g V →ₗ[R] C2 f U :=
  (pullFunctions a ha α hα 2).prodMap ((pullOneForms a ha α hα 1).prodMap (pullTwoForms a ha α hα 0))

private lemma totalPullback_ιTotal (c m : ℕ) (h : c + m = 2) (x : Cochains V (exteriorForms g m) c) :
    (exteriorCechTotalPullback a ha α hα).f 2 ((exteriorCechBicomplex g V).ιTotal up c m 2 h x) =
      (exteriorCechBicomplex f U).ιTotal up c m 2 h (pullExteriorCochain a ha α hα c m x) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map _ _ (exteriorCechBicomplexPullback a ha α hα) up c m 2 h) x

/-- In total degree two the three components pull back by the corresponding
ordinary cochain maps. -/
theorem exteriorCechTotalPullback_two (x : (exteriorCechTotal g V).X 2) :
    (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechTotalPullback a ha α hα).f 2 x) =
      pullTwoCochain a ha α hα ((exteriorTwoShortComplexIso g V).hom.τ₂ x) := by
  have hext : (exteriorCechTotalPullback a ha α hα).f 2 ≫ (exteriorTwoShortComplexIso f U).hom.τ₂ =
      (exteriorTwoShortComplexIso g V).hom.τ₂ ≫ ModuleCat.ofHom (pullTwoCochain a ha α hα) := by
    apply HomologicalComplex₂.total.hom_ext
    intro c m h
    change c + m = 2 at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    simp only [ConcreteCategory.comp_apply]
    rw [totalPullback_ιTotal]
    rcases (show (c = 2 ∧ m = 0) ∨ (c = 1 ∧ m = 1) ∨ (c = 0 ∧ m = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · erw [exteriorTwoShortComplexIso_ι₂₀, exteriorTwoShortComplexIso_ι₂₀]
      exact Prod.ext (pullExteriorCochain_zero a ha α hα 2 y)
        (Prod.ext (map_zero (pullOneForms a ha α hα 1)).symm (map_zero (pullTwoForms a ha α hα 0)).symm)
    · erw [exteriorTwoShortComplexIso_ι₁₁, exteriorTwoShortComplexIso_ι₁₁]
      exact Prod.ext (map_zero (pullFunctions a ha α hα 2)).symm
        (Prod.ext (pullExteriorCochain_one a ha α hα 1 y) (map_zero (pullTwoForms a ha α hα 0)).symm)
    · erw [exteriorTwoShortComplexIso_ι₀₂, exteriorTwoShortComplexIso_ι₀₂]
      exact Prod.ext (map_zero (pullFunctions a ha α hα 2)).symm
        (Prod.ext (map_zero (pullOneForms a ha α hα 1)).symm (pullExteriorCochain_two a ha α hα 0 y))
  have h := ConcreteCategory.congr_hom hext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

end Coordinates

section H2

variable [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

/-- Pullback of explicit degree-two relative de Rham classes along a morphism
with a compatible chart assignment, induced by the pullback of total complexes. -/
def exteriorCechH2Pullback : ModuleCat.of R (H2 g V) ⟶ ModuleCat.of R (H2 f U) :=
  (exteriorCechTotalH2Iso g V).inv ≫ homologyMap (exteriorCechTotalPullback a ha α hα) 2 ≫
    (exteriorCechTotalH2Iso f U).hom

lemma exteriorCechH2Pullback_hom (x : (exteriorCechTotal g V).homology 2) :
    exteriorCechH2Pullback a ha α hα ((exteriorCechTotalH2Iso g V).hom x) =
      (exteriorCechTotalH2Iso f U).hom (homologyMap (exteriorCechTotalPullback a ha α hα) 2 x) := by
  change ((exteriorCechTotalH2Iso g V).inv ≫ homologyMap (exteriorCechTotalPullback a ha α hα) 2 ≫
    (exteriorCechTotalH2Iso f U).hom) ((exteriorCechTotalH2Iso g V).hom x) = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]

/-- On the class of an explicit cocycle, the pullback is computed by the
cochain pullback in total degree two. -/
lemma exteriorCechH2Pullback_mkQ (k : cocyclesTwo g V) :
    exteriorCechH2Pullback a ha α hα ((boundariesTwo g V).mkQ k) =
      (boundariesTwo f U).mkQ ((exteriorCechTotalCyclesTwoIso f U).hom
        (cyclesMap (exteriorCechTotalPullback a ha α hα) 2
          ((exteriorCechTotalCyclesTwoIso g V).inv k))) := by
  have hk : (boundariesTwo g V).mkQ k = (exteriorCechTotalH2Iso g V).hom
      ((exteriorCechTotal g V).homologyπ 2 ((exteriorCechTotalCyclesTwoIso g V).inv k)) := by
    rw [exteriorCechTotalH2Iso_homologyπ, Iso.inv_hom_id_apply]
  rw [hk, exteriorCechH2Pullback_hom]
  have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (exteriorCechTotalPullback a ha α hα) 2) ((exteriorCechTotalCyclesTwoIso g V).inv k)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [hn, exteriorCechTotalH2Iso_homologyπ]

omit [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀] in
/-- The pulled back cycle has the componentwise pulled back coordinates. -/
lemma exteriorCechTotalCyclesTwoIso_pullback (k : cocyclesTwo g V) :
    ((exteriorCechTotalCyclesTwoIso f U).hom (cyclesMap (exteriorCechTotalPullback a ha α hα) 2
      ((exteriorCechTotalCyclesTwoIso g V).inv k))).val = pullTwoCochain a ha α hα k.val := by
  rw [exteriorCechTotalCyclesTwoIso_hom_val]
  have hc := ConcreteCategory.congr_hom (cyclesMap_i (exteriorCechTotalPullback a ha α hα) 2)
    ((exteriorCechTotalCyclesTwoIso g V).inv k)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
  rw [hc, exteriorCechTotalPullback_two, ← exteriorCechTotalCyclesTwoIso_hom_val, Iso.inv_hom_id_apply]

omit [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀] in
/-- The pullback of explicit degree-two cocycles is a cocycle. -/
lemma pullTwoCochain_mem_cocyclesTwo (k : cocyclesTwo g V) :
    pullTwoCochain a ha α hα k.val ∈ cocyclesTwo f U := by
  rw [← exteriorCechTotalCyclesTwoIso_pullback]
  exact Subtype.property _

/-- On the class of an explicit cocycle, the pullback is the class of the
componentwise pulled back cocycle. -/
theorem exteriorCechH2Pullback_mkQ_eq (k : cocyclesTwo g V) :
    exteriorCechH2Pullback a ha α hα ((boundariesTwo g V).mkQ k) =
      (boundariesTwo f U).mkQ ⟨_, pullTwoCochain_mem_cocyclesTwo a ha α hα k⟩ := by
  rw [exteriorCechH2Pullback_mkQ]
  exact congrArg _ (Subtype.ext (exteriorCechTotalCyclesTwoIso_pullback a ha α hα k))

/-- The class of a cocycle with only an overlap one-form component pulls back
to the class of the pulled back one-form cochain. -/
theorem exteriorCechH2Pullback_overlap (ω : Cochains V (oneForms g) 1)
    (hω : ((0, ω, 0) : C2 g V) ∈ cocyclesTwo g V)
    (hω' : ((0, pullOneForms a ha α hα 1 ω, 0) : C2 f U) ∈ cocyclesTwo f U) :
    exteriorCechH2Pullback a ha α hα ((boundariesTwo g V).mkQ ⟨_, hω⟩) =
      (boundariesTwo f U).mkQ ⟨_, hω'⟩ := by
  rw [exteriorCechH2Pullback_mkQ]
  apply congrArg
  apply Subtype.ext
  let x : Cochains V (exteriorForms g 1) 1 := cochainMap V (exteriorFormsOneIso g).inv 1 ω
  have hx : cochainMap V (exteriorFormsOneIso g).hom 1 x = ω := by
    funext σ
    have h := ConcreteCategory.congr_hom
      (Iso.inv_hom_id_app (exteriorFormsOneIso g) (op (inter (coverOpens V) σ))) (ω σ)
    rw [ConcreteCategory.comp_apply] at h
    simp only [x, cochainMap_apply]
    exact h
  have hi : (exteriorCechTotal g V).iCycles 2 ((exteriorCechTotalCyclesTwoIso g V).inv ⟨_, hω⟩) =
      (exteriorCechBicomplex g V).ιTotal up 1 1 2 rfl x := by
    apply (ModuleCat.mono_iff_injective (exteriorTwoShortComplexIso g V).hom.τ₂).1 inferInstance
    rw [← exteriorCechTotalCyclesTwoIso_hom_val, Iso.inv_hom_id_apply, exteriorTwoShortComplexIso_ι₁₁,
      hx]
  rw [exteriorCechTotalCyclesTwoIso_hom_val]
  have hc := ConcreteCategory.congr_hom (cyclesMap_i (exteriorCechTotalPullback a ha α hα) 2)
    ((exteriorCechTotalCyclesTwoIso g V).inv ⟨_, hω⟩)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
  rw [hc, hi]
  have hm := ConcreteCategory.congr_hom (HomologicalComplex₂.ιTotal_map _ _
    (exteriorCechBicomplexPullback a ha α hα) up 1 1 2 rfl) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hm
  change (exteriorTwoShortComplexIso f U).hom.τ₂
    ((HomologicalComplex₂.total.map (exteriorCechBicomplexPullback a ha α hα) up).f 2
      ((exteriorCechBicomplex g V).ιTotal up 1 1 2 rfl x)) = _
  rw [hm, exteriorCechBicomplexPullback_f, exteriorTwoShortComplexIso_ι₁₁]
  change ((0, cochainMap U (exteriorFormsOneIso f).hom 1 (pullExteriorCochain a ha α hα 1 1 x), 0) :
    C2 f U) = _
  rw [pullExteriorCochain_one, hx]

end H2

section Chern

open Langlands.AlgebraicGeometry.Picard RelativeForms

variable {L : LineBundle Y}

/-- Pull back the frames of a cover trivialization along a morphism with a
compatible chart assignment. -/
def CoverTrivialization.pullback (e : CoverTrivialization V L) :
    CoverTrivialization U ((LineBundle.pullback a).obj L) :=
  fun i => (e (α i)).pullbackOn a (hα i)

/-- The transition units of the pulled back frames are the pullbacks of the
transition units. -/
lemma transitionUnit_pullback (e : CoverTrivialization V L) (σ : Fin (1 + 1) → U.I₀) :
    transitionUnit (CoverTrivialization.pullback a α hα e) σ =
      Units.map (a.appLE (inter (coverOpens V) (α ∘ σ)) (inter (coverOpens U) σ)
        (Cech.inter_le_preimage a hα σ)).hom.toMonoidHom (transitionUnit e (α ∘ σ)) :=
  LocalFrame.transition_pullbackOn a (e (α (σ 0))) (e (α (σ 1)))
    (Cech.inter_le_apply (α ∘ σ) 0) (Cech.inter_le_apply (α ∘ σ) 1) (hα (σ 0)) (hα (σ 1))
    (Cech.inter_le_apply σ 0) (Cech.inter_le_apply σ 1) (Cech.inter_le_preimage a hα σ)

/-- The first Chern cocycle of the pulled back frames is the pullback of the
overlap one-forms of the first Chern cocycle. -/
theorem firstChernCocycle_pullback (e : CoverTrivialization V L) :
    firstChernCocycle f U ((LineBundle.pullback a).obj L) (CoverTrivialization.pullback a α hα e) =
      (0, pullOneForms a ha α hα 1 (firstChernCocycle g V L e).2.1, 0) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext σ
  change dlogSection f (transitionUnit (CoverTrivialization.pullback a α hα e) σ) =
    mapOne (tupleAlgHomOver a ha α hα σ) (dlogSection g (transitionUnit e (α ∘ σ)))
  rw [transitionUnit_pullback, dlogSection, dlogSection, mapOne_dlog]
  rfl

variable [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

/-- The pullback of the first Chern class of a line bundle is the first Chern
class of the pulled back line bundle, computed with the pulled back frames. -/
theorem firstChernClass_pullback (e : CoverTrivialization V L) :
    exteriorCechH2Pullback a ha α hα (firstChernClass g V L e) =
      firstChernClass f U ((LineBundle.pullback a).obj L) (CoverTrivialization.pullback a α hα e) := by
  have hω : ((0, (firstChernCocycle g V L e).2.1, 0) : C2 g V) ∈ cocyclesTwo g V :=
    firstChernCocycle_mem_cocyclesTwo g V L e
  have hω' : ((0, pullOneForms a ha α hα 1 (firstChernCocycle g V L e).2.1, 0) : C2 f U) ∈
      cocyclesTwo f U := by
    rw [← firstChernCocycle_pullback a ha α hα e]
    exact firstChernCocycle_mem_cocyclesTwo f U _ _
  calc exteriorCechH2Pullback a ha α hα (firstChernClass g V L e) =
        exteriorCechH2Pullback a ha α hα ((boundariesTwo g V).mkQ ⟨_, hω⟩) := rfl
    _ = (boundariesTwo f U).mkQ ⟨_, hω'⟩ := exteriorCechH2Pullback_overlap a ha α hα _ hω hω'
    _ = _ := by
      unfold firstChernClass
      congr 1
      exact Subtype.ext (firstChernCocycle_pullback a ha α hα e).symm

end Chern

end Langlands.AlgebraicGeometry.AffineCechDeRham
