import Langlands.Endoscopy.Weighted.FacetTameSplitFullLattice
import Langlands.Endoscopy.Weighted.FacetKPApartmentWeights
import Langlands.Endoscopy.Weighted.FacetAdjointLattice
import Langlands.Endoscopy.Weighted.InvariantWeightPairingProof

/-! # Weight projections along an embedding of a splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section Coefficients

variable {F l K : Type u} [Field F] [Field l] [Field K] [Algebra F l] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

/-- For any two coordinate systems, the weight projector for a rational
cocharacter after field extension intertwines with the geometric projector. -/
theorem lieAlongEmbedding_weightPart (j : l →ₐ[F] K)
    (ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {n n' : ℕ} (c : Lie.FiniteCoordinates G n) (c' : Lie.FiniteCoordinates (baseChanged F l G) n')
    (m : ℤ) (Y : Additive (lieKernel (baseChanged F l G) l)) :
    lieAlongEmbedding G j
      (c'.weightPart l (Dynamic.baseChangeCocharacter (baseMap F l) ψ) m Y) =
      c.weightPart K ψ m (lieAlongEmbedding G j Y) := by
  let E := Lie.kernelBaseChangeLinearEquiv F l G l
  let ψ' := Dynamic.baseChangeCocharacter (baseMap F l) ψ
  let f := lieKernelMapLinear G j
  let i := lieKernelMapLinear G (Algebra.ofId F l)
  obtain ⟨X, rfl⟩ := E.symm.surjective Y
  change f (E (c'.weightPart l ψ' m (E.symm X))) = c.weightPart K ψ m (f (E (E.symm X)))
  rw [LinearEquiv.apply_symm_apply]
  have hspan := Lie.mem_span_range_lieKernelMapLinear G l X
  induction hspan using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨Z, rfl⟩ := hZ
    have htop : Z ∈ ⨆ a : ℤ, weightSpace ψ (Gm.powerHom (Spec (CommRingCat.of F)) a) := by
      rw [Lie.iSup_weightSpace_powerHom_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun T =>
      f (E (c'.weightPart l ψ' m (E.symm (i T)))) = c.weightPart K ψ m (f (i T))) htop ?_ ?_ ?_
    · intro a T hT
      have hT' : E.symm (i T) ∈ weightSpace ψ' (Gm.powerHom (Spec (CommRingCat.of l)) a) :=
        InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace (K := l) ψ hT
      have hproj := c'.weightPart_lieKernelMapLinear l ψ' hT' m
      have hid : lieKernelMapLinear (baseChanged F l G) (Algebra.ofId l l) (E.symm (i T)) =
          E.symm (i T) := Lie.kernelCoefficientMap_id _ _
      rw [hid] at hproj
      have hfi : f (i T) = lieKernelMapLinear G (Algebra.ofId F K) T := by
        unfold f i
        rw [← Lie.kernelCoefficientMap_comp,
          show j.comp (Algebra.ofId F l) = Algebra.ofId F K from AlgHom.ext j.commutes]
      rw [hproj, hfi, c.weightPart_lieKernelMapLinear K ψ hT m]
      split_ifs
      · rw [LinearEquiv.apply_symm_apply, hfi]
      · rw [map_zero, map_zero]
    · simp
    · intro Y Z hY hZ
      simp only [map_add, hY, hZ]
  | zero => simp
  | add Y Z _ _ hY hZ => simp only [map_add, hY, hZ]
  | smul b Y _ hY => simp only [map_smul, map_smulₛₗ, hY]

end Coefficients

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
  {l : Type u} [Field l] [Algebra F l] (j : l →ₐ[F] SeparableClosure F)

/-- The rational coordinate formula extends linearly to all geometric Lie vectors. -/
theorem Chart.InApartment.expand_geometric_weightPart (hw : C.InApartment ψ w)
    {n : ℕ} (c : Lie.FiniteCoordinates C.G n) (m : ℤ)
    (X : Additive (lieKernel C.G (SeparableClosure F))) :
    C.expand.symm (c.weightPart (SeparableClosure F) ψ m X) =
      Chart.splitWeightPart w m (C.expand.symm X) := by
  have hspan := Lie.mem_span_range_lieKernelMapLinear C.G (SeparableClosure F) X
  induction hspan using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨Z, rfl⟩ := hZ
    rw [c.weightPart_lieKernelMapLinear_base]
    exact hw.expand_weightPart c m Z
  | zero =>
    simp [Chart.splitWeightPart]
    rfl
  | add Y Z _ _ hY hZ =>
    simp only [map_add, hY, hZ]
    unfold Chart.splitWeightPart
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases h : m = 0 <;> simp [h]
    · by_cases h : w (D.datum.root a) = m <;> simp [h]
  | smul b Y _ hY =>
    simp only [map_smul, hY]
    unfold Chart.splitWeightPart
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases h : m = 0 <;> simp [h]
    · by_cases h : w (D.datum.root a) = m <;> simp [h]

/-- If the rational cocharacter belongs to the chart apartment, then the
extended cocharacter's projectors preserve the split bounds over `l`. -/
theorem Chart.InApartment.splitBound_weightPart_alongEmbedding (hw : C.InApartment ψ w)
    {n n' : ℕ} (c : Lie.FiniteCoordinates C.G n)
    (c' : Lie.FiniteCoordinates (baseChanged F l C.G) n') (m : ℤ)
    {v : ToralPoint D ℚ} {d : ℚ} {Y : Additive (lieKernel (baseChanged F l C.G) l)}
    (hY : C.splitBound v d (lieAlongEmbedding C.G j Y)) :
    C.splitBound v d (lieAlongEmbedding C.G j
      (c'.weightPart l (Dynamic.baseChangeCocharacter (baseMap F l) ψ) m Y)) := by
  rw [lieAlongEmbedding_weightPart j ψ c c']
  unfold Chart.splitBound
  rw [hw.expand_geometric_weightPart c]
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · by_cases h : m = 0
    · simpa only [Chart.splitWeightPart, ite_eq_left h] using hY.1 χ
    · simp [Chart.splitWeightPart, h]
  · by_cases h : w (D.datum.root a) = m
    · simpa only [Chart.splitWeightPart, ite_eq_left h] using hY.2 a
    · simp [Chart.splitWeightPart, h]

end Chart

end Langlands.Endoscopy.Weighted.Facet
