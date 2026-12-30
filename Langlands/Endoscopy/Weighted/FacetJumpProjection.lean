import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent

/-! # Cocharacter projections in the chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Opposite
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ}
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}

local notation "K" => SeparableClosure F
local notation "base" => Spec (CommRingCat.of F)
local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)

/-- In a chart containing the cocharacter, the weight projector keeps the
coordinates of that weight. The toral coordinates all have weight zero. -/
theorem InApartment.weightPart_coords (h : C.InApartment ν w)
    {N : ℕ} (c : Lie.FiniteCoordinates C.G N) (m : ℤ) (X : RationalLie.Space C.G) :
    let Y := C.expand.symm (extLie X)
    C.expand.symm (c.weightPart K ν m (extLie X)) =
      (if m = 0 then Y.1 else 0, fun a : R => if w (D.datum.root a) = m then Y.2 a else 0) := by
  have ht : X ∈ ⨆ n : ℤ, weightSpace ν (Gm.powerHom base n) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Z =>
    C.expand.symm (c.weightPart K ν m (extLie Z)) =
      (if m = 0 then (C.expand.symm (extLie Z)).1 else 0,
        fun a : R => if w (D.datum.root a) = m then (C.expand.symm (extLie Z)).2 a else 0)) ht ?_ ?_ ?_
  · intro n Z hZ
    obtain ⟨htor, hroot⟩ := h.weight_support hZ
    rw [c.weightPart_lieKernelMapLinear K ν hZ m]
    by_cases hmn : m = n
    · subst m
      rw [ite_eq_left rfl]
      refine Prod.ext ?_ (funext fun a => ?_)
      · by_cases hn : n = 0
        · exact (ite_eq_left hn).symm
        · exact (htor hn).trans (ite_eq_right hn).symm
      · by_cases ha : w (D.datum.root a) = n
        · exact (ite_eq_left ha).symm
        · exact (hroot a ha).trans (ite_eq_right ha).symm
    · rw [ite_eq_right hmn, map_zero]
      refine Prod.ext ?_ (funext fun a => ?_)
      · by_cases hm : m = 0
        · rw [ite_eq_left hm]; exact (htor (fun hn => hmn (hm.trans hn.symm))).symm
        · simp only [ite_eq_right hm, Prod.fst_zero]
      · by_cases ha : w (D.datum.root a) = m
        · simp only [ite_eq_left ha, Prod.snd_zero, Pi.zero_apply]
          exact (hroot a (fun he => hmn (ha.symm.trans he))).symm
        · simp only [ite_eq_right ha, Prod.snd_zero, Pi.zero_apply]
  · simp
    rfl
  · intro X Y hX hY
    rw [map_add, map_add, map_add, hX, hY, map_add]
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases hm : m = 0 <;> simp [hm]
    · by_cases ha : w (D.datum.root a) = m <;> simp [ha]

/-- In particular the projected extension of a rational vector still satisfies
its split bound. -/
theorem InApartment.splitBound_weightPart_ext (h : C.InApartment ν w)
    {N : ℕ} (c : Lie.FiniteCoordinates C.G N) (m : ℤ) {X : RationalLie.Space C.G}
    (hX : C.splitBound v d (extLie X)) :
    C.splitBound v d (c.weightPart K ν m (extLie X)) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [h.weightPart_coords c m X]
    by_cases hm : m = 0
    · simpa only [ite_eq_left hm] using hX.1 χ
    · simp [hm]
  · rw [h.weightPart_coords c m X]
    by_cases ha : w (D.datum.root a) = m
    · simpa only [ite_eq_left ha] using hX.2 a
    · simp [ha]

/-- In the dynamic unipotent subgroup the diagonal blocks of the adjoint
action are the identity. Thus one can remove the unipotent from a bound on
the translate of a single weight vector. -/
theorem InApartment.splitBound_of_unipotent_smul (h : C.InApartment ν w)
    {u : rationalPoints C.G} (hu : u ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)))
    {m : ℤ} {X : RationalLie.Space C.G} (hX : X ∈ weightSpace ν (Gm.powerHom base m))
    (huX : C.splitBound v d (extLie (u • X))) : C.splitBound v d (extLie X) := by
  have : Smooth C.G.X.hom := C.redG.smooth
  let c := Lie.finiteCoordinates C.G
  have he : Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G u) ∈
      (Dynamic.unipotent ν).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) K))) := by
    rw [Lie.affineMap_apply]
    exact (Dynamic.unipotent ν).comp_mem _ ((Dynamic.unipotent ν).comp_mem
      (ringTestSelfIso F).hom hu)
  have hπ : c.weightPart K ν m (extLie X) = extLie X :=
    (c.weightPart_lieKernelMapLinear K ν hX m).trans (ite_eq_left rfl)
  have hid : c.weightPart K ν m * C.geometricAdjoint u * c.weightPart K ν m =
      c.weightPart K ν m := c.weightPart_mul_adjoint_mul_of_mem_unipotent K ν _ he m
  have hdiag := LinearMap.congr_fun hid (extLie X)
  rw [Module.End.mul_apply, Module.End.mul_apply, hπ] at hdiag
  have hproj := h.splitBound_weightPart_ext c m huX
  have hact : extLie (u • X) = C.geometricAdjoint u (extLie X) := C.extend_smul u X
  rwa [hact, hdiag] at hproj

end Langlands.Endoscopy.Weighted.Facet.Chart
