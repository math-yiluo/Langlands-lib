import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Removing a unipotent factor on a single weight space -/

noncomputable section
universe i x y r u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.Facet.Chart
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}

local notation "K" => SeparableClosure F
local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)
local notation "Ad" => (fun g : rationalPoints C.G =>
  adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g))
local notation "part" => Lie.FiniteCoordinates.weightPart (Lie.finiteCoordinates C.G) K

/-- On rational vectors, the geometric weight projector selects exactly the root
coordinates of the given weight and retains the toral coordinates only in weight zero. -/
private theorem InApartment.part_coordinates (h : C.InApartment ν w) (n : ℤ)
    (X : RationalLie.Space C.G) :
    C.expand.symm (part ν n (extLie X)) =
      (if n = 0 then (C.expand.symm (extLie X)).1 else 0,
        fun a : R => if w (D.datum.root a) = n then (C.expand.symm (extLie X)).2 a else 0) := by
  have hX : X ∈ ⨆ m : ℤ, weightSpace ν (Gm.powerHom _ m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun X =>
    C.expand.symm (part ν n (extLie X)) =
      (if n = 0 then (C.expand.symm (extLie X)).1 else 0,
        fun a : R => if w (D.datum.root a) = n then (C.expand.symm (extLie X)).2 a else 0))
    hX ?_ (by simp; rfl) ?_
  · intro m X hX
    obtain ⟨h0, hr⟩ := h.weight_support hX
    rw [Lie.FiniteCoordinates.weightPart_lieKernelMapLinear _ _ _ hX]
    by_cases he : n = m
    · subst m
      rw [ite_eq_left rfl]
      refine Prod.ext ?_ (funext fun a => ?_)
      · by_cases hn : n = 0
        · exact (ite_eq_left hn).symm
        · exact (h0 hn).trans (ite_eq_right hn).symm
      · by_cases ha : w (D.datum.root a) = n
        · exact (ite_eq_left ha).symm
        · exact (hr a ha).trans (ite_eq_right ha).symm
    · rw [ite_eq_right he, map_zero]
      refine Prod.ext ?_ (funext fun a => ?_)
      · by_cases hn : n = 0
        · exact ((h0 (fun hm => he (hn.trans hm.symm))).symm.trans (ite_eq_left hn).symm)
        · exact (ite_eq_right hn).symm
      · by_cases ha : w (D.datum.root a) = n
        · exact ((hr a (fun hm => he (ha.symm.trans hm))).symm.trans (ite_eq_left ha).symm)
        · exact (ite_eq_right ha).symm
  · intro X Y hX hY
    rw [map_add, map_add, map_add, hX, hY, map_add]
    refine Prod.ext ?_ (funext fun a => ?_)
    · simp only [Prod.fst_add]; split <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]; split <;> simp

/-- Each weight projection for an apartment cocharacter preserves every chart bound
on the extension of a rational Lie vector. -/
theorem InApartment.splitBound_part (h : C.InApartment ν w) (n : ℤ)
    {v : ToralPoint D ℚ} {d : ℚ} {X : RationalLie.Space C.G}
    (hX : C.splitBound v d (extLie X)) : C.splitBound v d (part ν n (extLie X)) := by
  unfold splitBound at hX ⊢
  rw [h.part_coordinates n X]
  constructor
  · intro χ
    by_cases hn : n = 0
    · simpa only [ite_eq_left hn] using hX.1 χ
    · simp [hn]
  · intro a
    by_cases ha : w (D.datum.root a) = n
    · simpa only [ite_eq_left ha] using hX.2 a
    · simp [ha]

/-- The unipotent radical acts trivially on the diagonal weight block. -/
theorem InApartment.splitBound_of_unipotent (h : C.InApartment ν w)
    {v : ToralPoint D ℚ} {d : ℚ} {g : rationalPoints C.G}
    (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)))
    {n : ℤ} {X : RationalLie.Space C.G} (hX : X ∈ weightSpace ν (Gm.powerHom _ n))
    (hb : C.splitBound v d (extLie (Ad g X))) : C.splitBound v d (extLie X) := by
  have hproj := h.splitBound_part n hb
  have hf : part ν n (extLie X) = extLie X := by
    rw [Lie.FiniteCoordinates.weightPart_lieKernelMapLinear _ _ _ hX, ite_eq_left rfl]
  have hu : part ν n * C.geometricAdjoint g * part ν n = part ν n := by
    refine (Lie.finiteCoordinates C.G).weightPart_mul_adjoint_mul_of_mem_unipotent K ν
      (Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G g)) ?_ n
    rw [Lie.affineMap_apply]
    exact (Dynamic.unipotent ν).comp_mem _
      ((Dynamic.unipotent ν).comp_mem (ringTestSelfIso F).hom hg)
  have he := DFunLike.congr_fun hu (extLie X)
  rw [Module.End.mul_apply, Module.End.mul_apply, hf] at he
  rw [adjoint_naturality] at hproj
  change C.splitBound v d (part ν n (C.geometricAdjoint g (extLie X))) at hproj
  rwa [he] at hproj

/-- Remove `u` from `Ad(h u) X` when `h` carries the defining cocharacter into the
chart apartment and `X` is homogeneous. -/
theorem InApartment.splitBound_remove_unipotent (h : rationalPoints C.G)
    (hc : C.InApartment (ν ≫ (C.G.innerIso h).hom) w)
    {v : ToralPoint D ℚ} {d : ℚ} {g : rationalPoints C.G}
    (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)))
    {n : ℤ} {X : RationalLie.Space C.G} (hX : X ∈ weightSpace ν (Gm.powerHom _ n))
    (hb : C.splitBound v d (extLie (Ad (h * g) X))) : C.splitBound v d (extLie (Ad h X)) := by
  have hx := lieKernelHomLinear_mem_weightSpace (C.G.innerIso h).hom ν _ hX
  rw [Lie.targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv] at hx
  have hu : h * g * h⁻¹ ∈ (Dynamic.unipotent (ν ≫ (C.G.innerIso h).hom)).carrier (Over.mk (𝟙 _)) := by
    have h' : g ≫ (C.G.innerIso h).hom.hom.hom ∈
        (Dynamic.unipotent (ν ≫ (C.G.innerIso h).hom)).carrier (Over.mk (𝟙 _)) :=
      Dynamic.unipotent_le_comap ν (C.G.innerIso h).hom _ hg
    rwa [GroupScheme.comp_innerIso_hom, constantPoint_self] at h'
  apply hc.splitBound_of_unipotent hu hx
  rwa [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

end Langlands.Endoscopy.Weighted.Facet.Chart
