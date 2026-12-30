import Langlands.Endoscopy.LieKernel.TorusProfileCutoff
import Langlands.Endoscopy.LieKernel.TorusMatrixFrame
import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.Endoscopy.Weighted.AdjointSliceNearOne
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SpecMatrix
import Langlands.Endoscopy.Cover.PinnedDualContinuity
import Langlands.Representation.Plancherel.RationalTwistStabilizer

/-! # Uniform cutoffs on the fibres of nearby regular centralizers -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances Matrix
open HarishChandraSchwartz

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

namespace TorusCutoff

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {I : Type} [Fintype I] [DecidableEq I]

/-- Extend the matrix homomorphism by base change of sections. -/
def extended (E : Type u) [Field E] [Algebra F E] (ρ : MatrixRepresentation G I) :
    rationalPoints G →* GL I E :=
  let b := Spec.map (CommRingCat.ofHom (algebraMap F E))
  (ρ.baseChange b).rationalMatrix.comp (baseChangeSectionHom b G)

/-- Over a separable closure the centralizer acts diagonally in one basis. -/
theorem diagonalize (E : Type u) [Field E] [Algebra F E] [IsSepClosure F E]
    (ρ : MatrixRepresentation G I) (x : Space G) (hx : Regular G x) :
    ∃ (Q : GL I E) (c : torus G x → I → Eˣ), ∀ z : torus G x,
      (Q * extended E ρ z.val * Q⁻¹).val = Matrix.diagonal (fun i => (c z i : E)) := by
  obtain ⟨-, S, t, ht, hrep⟩ := hx
  let b := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := E) S ht.1
  obtain ⟨q, χ, hd⟩ := (ρ.baseChange b).exists_hasTorusCharacterDiagonal
    (T := (CommGroupScheme.baseChange b).obj S) ((GroupScheme.baseChange b).map t) hs
  let Q := (MatrixRepresentation.standard I (CommRingCat.of E)).rationalMatrix q
  have lift (z : torus G x) : ∃ y : rationalPoints S.toGrp, y ≫ t.hom.hom = z.val := by
    obtain ⟨z,hz⟩ := z
    rw [CartansProof.torus_eq_range hrep] at hz
    exact SubgroupFunctor.mem_range.mp hz
  choose y hy using lift
  refine ⟨Q, fun z i => rationalCharacterEval (χ i) (baseChangeSectionHom b S.toGrp (y z)),
    fun z => ?_⟩
  have h := hd.rationalPoint (baseChangeSectionHom b S.toGrp (y z))
  rw [MatrixRepresentation.conjugate_rationalMatrix, rationalPoints.map_apply,
    ← baseChangeSectionHom_naturality, hy] at h
  simp only [characterValues_apply, AddEquiv.symm_apply_apply] at h
  exact h

omit [IsAffineHom G.X.hom] in
theorem extended_entry (E : Type u) [Field E] [Algebra F E] (ρ : MatrixRepresentation G I)
    (g : rationalPoints G) (i j : I) :
    (extended E ρ g).val i j = algebraMap F E ((ρ.rationalMatrix g).val i j) := by
  have he := ρ.rationalMatrix_baseChangeSectionHom (CommRingCat.ofHom (algebraMap F E)) g
  exact congrArg (fun M : Matrix I I E => M i j) he

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Continuity of scalar extension uses the original topology on the local field. -/
theorem continuous_extension (E : Type u) [NormedField E] [Algebra F E]
    (he : ∀ x, ‖algebraMap F E x‖ = LocalField.residueNormalizedAbsoluteValue F x) :
    Continuous (algebraMap F E) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
    (continuous_id.sub (continuous_const (y := x)))
  have hlt : LocalField.residueNormalizedAbsoluteValue F (x - x) < ε := by simpa using hε
  filter_upwards [(h.continuousAt (x := x)) (Iio_mem_nhds hlt)] with y hy
  rw [dist_eq_norm, ← map_sub, he]
  exact hy

theorem continuous_extended (E : Type u) [NormedField E] [Algebra F E]
    (he : ∀ x, ‖algebraMap F E x‖ = LocalField.residueNormalizedAbsoluteValue F x)
    (ρ : MatrixRepresentation G I) : Continuous fun g => (extended E ρ g).val := by
  apply continuous_matrix
  intro i j
  simp only [extended_entry]
  exact (continuous_extension E he).comp (ρ.continuous_rationalMatrix_entry i j)

variable [Nonempty I]

omit [IsAffineHom G.X.hom] in
/-- Extension preserves the height since both matrix and inverse entries have the same norm. -/
theorem extended_height (E : Type u) [NormedField E] [Algebra F E]
    (he : ∀ x, ‖algebraMap F E x‖ = LocalField.residueNormalizedAbsoluteValue F x)
    (ρ : MatrixRepresentation G I) (g : rationalPoints G) :
    rationalHeight (F := F) ρ g = Real.log (glNorm (extended E ρ g)) := by
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have eq (a : rationalPoints G) (i j : I) :
      ‖(extended E ρ a).val i j‖ = ‖(ρ.rationalMatrix a).val i j‖ := by
    rw [extended_entry, he]
    rfl
  have ei (i j : I) := eq g⁻¹ i j
  simp only [map_inv] at ei
  change Real.log (glNorm (ρ.rationalMatrix g)) = _
  apply congrArg Real.log
  apply le_antisymm
  · apply glNorm_le
    · intro i j
      rw [← eq]
      exact norm_le_glNorm _ i j
    · intro i j
      rw [← ei]
      exact norm_inv_le_glNorm _ i j
  · apply glNorm_le
    · intro i j
      rw [eq]
      exact norm_le_glNorm _ i j
    · intro i j
      rw [ei]
      exact norm_inv_le_glNorm _ i j

variable [CharZero F] [LocallyOfFiniteType G.X.hom]

/-- The fixed regular torus has a diagonal frame with an open subgroup acting by
small perturbations and preserving height. -/
theorem regular_frame (ρ : MatrixRepresentation G I) (x : Space G) (hx : Regular G x) :
    ∃ a : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean a ∧
      let := a.toNormedField
      ∃ (A : Frame (torus G x) (rationalHeight (F := F) ρ) I (AlgebraicClosure F))
        (K : OpenSubgroup (rationalPoints G)),
        (∀ k ∈ K, Small (A.M k)) ∧ ∀ k ∈ K, rationalHeight (F := F) ρ k = 0 := by
  obtain ⟨a,hna,he⟩ := extend_abs F
  refine ⟨a,hna,?_⟩
  let := a.toNormedField
  have : IsUltrametricDist (AlgebraicClosure F) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  obtain ⟨Q,c,hd⟩ := diagonalize (AlgebraicClosure F) ρ x hx
  obtain ⟨A,hs⟩ := matrix_frame (torus G x) (rationalHeight (F := F) ρ)
    (extended (AlgebraicClosure F) ρ) (continuous_extended _ he ρ) (extended_height _ he ρ) Q c hd
  have := Plancherel.rationalPoints_nonarchimedeanGroup G
  obtain ⟨K,hK⟩ := NonarchimedeanGroup.is_nonarchimedean
    ({k | Small (A.M k)} ∩ (rationalHeightSubgroup (F := F) ρ : Set (rationalPoints G)))
    (inter_mem hs ((isOpen_rationalHeightSubgroup ρ).mem_nhds (one_mem _)))
  refine ⟨A, K, fun _ hk => (hK hk).1, fun k hk => ?_⟩
  simpa only [mul_one, rationalHeight_one] using
    rationalHeight_mul_mul ρ (hK hk).2 (one_mem _) 1

open RegularLocal in
/-- Choose the conjugators in the same subgroup that fixes all the cutoffs. -/
theorem nearby (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x)
    (K : OpenSubgroup (rationalPoints G)) :
    {y | ∃ k ∈ K, SendsTorus G x y k} ∈ 𝓝 x := by
  obtain ⟨M,hM,hgood⟩ := exists_good_nhds hG x hx
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : Smooth G.X.hom := hG.smooth
  have hsup : Cartan G x ⊔ LinearMap.range (LieAlgebra.ad F (Space G) x) = ⊤ :=
    sup_range_eq_top (Cartan G x) x (ker_ad_eq_cartan x) (cartan_le_comap (mem_cartan_self x)) hx.1
  apply Filter.mem_of_superset (RationalLie.adjointSlice_nhds_one G x (Cartan G x)
    (mem_cartan_self x) hsup hM K.mem_nhds_one)
  rintro _ ⟨k,hk,v,hv,hvM,rfl⟩
  exact ⟨k,hk,sendsTorus_smul k (hgood v hv hvM).2.1⟩

omit [CharZero F] in
/-- Coherent measures convert conjugation of subgroups into a change of variables
with no scalar factor. -/
theorem transport {dg : Ambient G} {m : Measures G dg} (hm : CoherentMeasures G dg m)
    {x y : Space G} (hx : Regular G x) (hy : Regular G y) {k : rationalPoints G}
    (hk : SendsTorus G x y k) {w : rationalPoints G → ℂ} (hw : Continuous w)
    (hi : ∀ g, w (k*g) = w g) (g : rationalPoints G) :
    (∫ t : torus G y, w (t.val * g) ∂(m y hy).dh) =
      ∫ t : torus G x, w (t.val * (k⁻¹ * g)) ∂(m x hx).dh := by
  have hf : Continuous (fun z => w (z * g)) := hw.comp (continuous_id.mul continuous_const)
  have hc : Continuous (fun t : torus G x => k * t.val * k⁻¹) :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  rw [← integral_map (φ := (Subtype.val : torus G y → rationalPoints G))
    measurable_subtype_coe.aemeasurable (f := fun z => w (z * g)) hf.aestronglyMeasurable,
    ← hm x y hx hy k hk,
    integral_map hc.aemeasurable hf.aestronglyMeasurable]
  simp only [mul_assoc, hi]

end TorusCutoff

open TorusCutoff in
/-- A single compactly supported cutoff works on every required fibre in a fixed
neighbourhood of a regular point, with linear growth in the height parameter. -/
theorem regularTorusCutoff : RegularTorusCutoffStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG N ρ hρ dg m hm x hx
  obtain ⟨a,hna,A,K,hs,hzero⟩ := regular_frame ρ x hx
  let := a.toNormedField
  have : IsUltrametricDist (AlgebraicClosure F) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  have L : Length (rationalHeight (F := F) ρ) :=
    ⟨rationalHeight_nonneg ρ, rationalHeight_one ρ, rationalHeight_inv ρ, rationalHeight_mul_le ρ⟩
  obtain ⟨c,hc,hw⟩ := A.cutoff K.toSubgroup L (isCompact_rationalHeight_le ρ hρ)
    (RationalLie.stabilizerStatement G x).1 K.isOpen hs hzero (m x hx).dh
  refine ⟨_, nearby hG x hx K, c, 1, hc, fun R hR => ?_⟩
  obtain ⟨w,hcont,hcompact,hn,hb,hi,hint⟩ := hw R hR
  rw [pow_one]
  refine ⟨w,hcont,hcompact,hn,hb,?_⟩
  rintro y ⟨k,hk,hsend⟩ hy g hg
  rw [transport hm hx hy hsend hcont (hi k hk) g]
  apply hint
  apply (L.mul k⁻¹ g).trans
  rwa [L.inv, hzero k hk, zero_add]

end Langlands.Endoscopy.LieKernel
