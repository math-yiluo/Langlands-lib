import Langlands.AbelianScheme.ComplexAppellHumbertProof
import Langlands.AlgebraicGeometry.LinearSystem.CoordinateIdentity
import Langlands.AlgebraicGeometry.Modules.PullbackSectionOpenProof
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints
import Langlands.AlgebraicGeometry.ProjectiveSpace.ChartPointCoordinates

/-! # Exponential coordinates from homogeneous projective coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter Topology
open Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.LinearSystem Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.SeveralComplex

namespace Langlands.AbelianScheme.AppellHumbert

open ProjectiveChartPoints

variable {A : AbelianScheme ComplexBase}

/-- A covering family of frames with compatible holomorphic values along the exponential
supplies an exponential coordinate. A common transformation rule of these values under the
periods is inherited by every local section. -/
private theorem exists_coordinate_of_cover (u : ComplexExponential A) {L : LineBundle A.X.left}
    {ι : Type} (frame : ι → FrameIndex L) (cover : ∀ z, ∃ i, u.expPoint z ∈ (frame i).T)
    (θ : ι → (Fin u.dimension → ℂ) → ℂ)
    (hθ : ∀ i, DifferentiableOn ℂ (θ i) {z | u.expPoint z ∈ (frame i).T})
    (hθ0 : ∀ i z, u.expPoint z ∈ (frame i).T → θ i z ≠ 0)
    (htrans : ∀ i j z, u.expPoint z ∈ (frame i).T → u.expPoint z ∈ (frame j).T →
      θ j z = (periodicCocycle u L).G (frame i) (frame j) z * θ i z)
    {F : ComplexIntegralAlternatingForm u.periodLattice} {α : u.periodLattice → ℂ}
    (hα : ∀ l, ‖α l‖ = 1)
    (hperiod : ∀ i (l : u.periodLattice) z, θ i (z + l) = appellHumbertFactor F.realForm α l z * θ i z) :
    ∃ c : ExponentialCoordinate u L, c.IsAppellHumbert F α := by
  let D := periodicCocycle u L
  let chosen (z : Fin u.dimension → ℂ) : FrameIndex L := frame (cover z).choose
  have hchosen (z : Fin u.dimension → ℂ) : u.expPoint z ∈ (chosen z).T := (cover z).choose_spec
  let c (f : FrameIndex L) (z : Fin u.dimension → ℂ) := D.G (chosen z) f z * θ (cover z).choose z
  have hc_eq (f : FrameIndex L) (i : ι) {z} (hi : u.expPoint z ∈ (frame i).T)
      (hf : u.expPoint z ∈ f.T) : c f z = D.G (frame i) f z * θ i z := by
    change D.G (chosen z) f z * θ (cover z).choose z = _
    rw [htrans i (cover z).choose z hi (hchosen z)]
    change D.G (chosen z) f z * (D.G (frame i) (chosen z) z * θ i z) = _
    rw [← mul_assoc, mul_comm (D.G (chosen z) f z), D.G_mul _ _ _ _ hi (hchosen z) hf]
  have hcd (f : FrameIndex L) : DifferentiableOn ℂ (c f) {z | u.expPoint z ∈ f.T} := by
    intro z hz
    obtain ⟨i, hi⟩ := cover z
    have hval : AnalyticAt ℂ (D.G (frame i) f) z := analyticAt_val u _ ⟨hi, hz⟩
    have hθi := analyticAt_of_differentiableOn (isOpen_setOf_expPoint_mem u (frame i).T) (hθ i) hi
    refine ((hval.mul hθi).congr ?_).differentiableAt.differentiableWithinAt
    filter_upwards [(isOpen_setOf_expPoint_mem u ((frame i).T ⊓ f.T)).mem_nhds ⟨hi, hz⟩]
      with w hw
    exact (hc_eq f i hw.1 hw.2).symm
  have hc0 (f : FrameIndex L) (z) (hf : u.expPoint z ∈ f.T) : c f z ≠ 0 :=
    mul_ne_zero (D.G_ne_zero _ _ _ (hchosen z) hf) (hθ0 _ z (hchosen z))
  have hc (f g : FrameIndex L) (z) (hf : u.expPoint z ∈ f.T) (hg : u.expPoint z ∈ g.T) :
      c g z = D.G f g z * c f z := by
    change D.G (chosen z) g z * θ (cover z).choose z =
      D.G f g z * (D.G (chosen z) f z * θ (cover z).choose z)
    rw [← mul_assoc, mul_comm (D.G f g z), D.G_mul _ _ _ _ (hchosen z) hf hg]
  refine ⟨exponentialCoordinate u c hcd hc0 hc, hα, ?_⟩
  have formula (i : ι) {U : A.X.left.Opens} (s : Γ(L.obj, U)) {z}
      (hU : u.expPoint z ∈ U) (hi : u.expPoint z ∈ (frame i).T) :
      (exponentialCoordinate u c hcd hc0 hc).coord U s z =
        val u _ (coeff L (frame i) s) z * θ i z := by
    change coordOf u L c U s z = _
    rw [coordOf_eq u c hc (frame i) s hU hi, hc_eq (frame i) i hi hi, ← htrans i i z hi hi]
  intro U s l z hz
  obtain ⟨i, hi⟩ := cover z
  have hp := expPoint_add_of_mem u l.property z
  rw [formula i s (hp ▸ hz) (hp ▸ hi), formula i s hz hi,
    val_add_of_mem u _ _ l.property z, hperiod]
  ring

variable {N : ℕ} (f : A.X ⟶ projectiveOver N)

/-- The pullback of `𝒪(1)` along a morphism to complex projective space. -/
abbrev pullbackProjectiveTwist : LineBundle A.X.left :=
  (LineBundle.pullback f.left).obj (projectiveCoordinateLineBundle ℂ N)

private abbrev coordinateOpen (i : Fin (N + 1)) : A.X.left.Opens :=
  f.left ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N i

private abbrev coordinateSection (i : Fin (N + 1)) : GlobalSections (pullbackProjectiveTwist f).obj :=
  pullbackSection f.left (twistOne ℂ N) (twistOneCoordinate ℂ N i)

/-- The pullback of `Xᵢ` frames the pulled-back twist over the inverse image of `D₊(Xᵢ)`. -/
abbrev pullbackProjectiveFrame (i : Fin (N + 1)) : FrameIndex (pullbackProjectiveTwist f) :=
  ⟨⟨coordinateOpen f i, sectionRes _ (coordinateSection f i) _⟩,
    isFrameOn_sectionRes _ _ (by
      have h := lineBundlePullbackSectionOpen _ _ f.left (projectiveCoordinateLineBundle ℂ N)
        (twistOneCoordinate ℂ N i)
      change trivializationOpen (pullbackProjectiveTwist f).obj (coordinateSection f i) =
        f.left ⁻¹ᵁ trivializationOpen (twistOne ℂ N) (twistOneCoordinate ℂ N i) at h
      rw [h, projectiveSpaceCoordinateGenerationOpen])⟩

private theorem transition_pullbackProjectiveFrame (i j : Fin (N + 1)) :
    ((transition (pullbackProjectiveFrame f i) (pullbackProjectiveFrame f j)).val :
      Γ(A.X.left, coordinateOpen f i ⊓ coordinateOpen f j)) =
      A.X.left.presheaf.map (homOfLE inf_le_left).op
        (f.left.app _ (projectiveSpaceCoordinateRatio ℂ N i j)) := by
  let W := coordinateOpen f i ⊓ coordinateOpen f j
  change CocycleGluing.frameCoeff (pullbackProjectiveFrame f i).isFrameOn inf_le_left _ = _
  refine CocycleGluing.frameCoeff_eq (pullbackProjectiveFrame f i).isFrameOn inf_le_left ?_
  change _ • (pullbackProjectiveTwist f).obj.presheaf.map
      (homOfLE (inf_le_left : W ≤ coordinateOpen f i)).op (sectionRes _ (coordinateSection f i) _) =
    (pullbackProjectiveTwist f).obj.presheaf.map
      (homOfLE (inf_le_right : W ≤ coordinateOpen f j)).op (sectionRes _ (coordinateSection f j) _)
  rw [sectionRes_res, sectionRes_res]
  have h : sectionRes (pullbackProjectiveTwist f).obj (coordinateSection f j) (coordinateOpen f i) =
      f.left.app _ (projectiveSpaceCoordinateRatio ℂ N i j) •
        sectionRes (pullbackProjectiveTwist f).obj (coordinateSection f i) (coordinateOpen f i) :=
    pullbackSection_restrict_smul f.left (twistOne ℂ N) (twistOneCoordinate ℂ N j)
      (twistOneCoordinate ℂ N i) _ _ (twistOneCoordinate_restrict_coordinateOpen ℂ N i j)
  have hr := congrArg ((pullbackProjectiveTwist f).obj.presheaf.map
    (homOfLE (inf_le_left : W ≤ coordinateOpen f i)).op) h
  simpa only [Scheme.Modules.map_smul, sectionRes_res] using hr.symm

private theorem projPoint_mem_coordinateOpen {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (i : Fin (N + 1)) :
    (projPoint N v).left (IsLocalRing.closedPoint ℂ) ∈ projectiveSpaceCoordinateOpen ℂ N i ↔
      v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne_zero N hv
  rw [projPoint_eq N v j hj, mem_projectiveSpaceCoordinateOpen]
  change MvPolynomial.X i ∉ (chartPoint N j (coordinateChartMap N v j hj)
    (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔ v i ≠ 0
  rw [(hasCoordinates_chartPoint N v j hj) 1 _ (MvPolynomial.isHomogeneous_X ℂ i), MvPolynomial.eval_X]

private theorem projPoint_localValue_ratio (v : Fin (N + 1) → ℂ) (i j : Fin (N + 1))
    (hi : v i ≠ 0) :
    localValue (projectiveOver N) _ (projectiveSpaceCoordinateRatio ℂ N i j) (projPoint N v) =
      v j / v i := by
  have hm := (projPoint_mem_coordinateOpen (show v ≠ 0 from fun h => hi (congrFun h i)) i).2 hi
  rw [projPoint_eq N v i hi] at hm ⊢
  rw [localValue_of_mem _ hm, pointEval_germ_eq_appLE]
  exact (chartPoint_appLE_awayToSection N i (coordinateChartMap N v i hi) _ _).trans
    (coordinateChartMap_ratio N v i hi j)

/-- A lift of the projective point of a morphism along the exponential to holomorphic
homogeneous coordinates gives the corresponding automorphy law on the pulled-back twist. -/
theorem exists_coordinate_pullbackProjectiveTwist (u : ComplexExponential A)
    (θ : (Fin u.dimension → ℂ) → Fin (N + 1) → ℂ) (hθ : Differentiable ℂ θ)
    (hθ0 : ∀ z, θ z ≠ 0) (hproj : ∀ z, (u.exp z).toMul ≫ f = projPoint N (θ z))
    {F : ComplexIntegralAlternatingForm u.periodLattice} {α : u.periodLattice → ℂ}
    (hα : ∀ l, ‖α l‖ = 1)
    (hperiod : ∀ (l : u.periodLattice) z, θ (z + l) = appellHumbertFactor F.realForm α l z • θ z) :
    ∃ c : ExponentialCoordinate u (pullbackProjectiveTwist f), c.IsAppellHumbert F α := by
  have hmem (i : Fin (N + 1)) (z) : u.expPoint z ∈ (pullbackProjectiveFrame f i).T ↔ θ z i ≠ 0 := by
    change ((u.exp z).toMul ≫ f).left (IsLocalRing.closedPoint ℂ) ∈
      projectiveSpaceCoordinateOpen ℂ N i ↔ _
    rw [hproj z]
    exact projPoint_mem_coordinateOpen (hθ0 z) i
  refine exists_coordinate_of_cover u (pullbackProjectiveFrame f) (fun z => ?_)
    (fun i z => θ z i) (fun i => (differentiable_pi.mp hθ i).differentiableOn)
    (fun i z => (hmem i z).mp) (fun i j z hi hj => ?_) hα
    (fun i l z => congrFun (hperiod l z) i)
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero N (hθ0 z)
    exact ⟨i, (hmem i z).mpr hi⟩
  · have hm : u.expPoint z ∈ coordinateOpen f i ⊓ coordinateOpen f j := ⟨hi, hj⟩
    change θ z j = val u _ ((transition (pullbackProjectiveFrame f i) (pullbackProjectiveFrame f j)).val :
      Γ(A.X.left, coordinateOpen f i ⊓ coordinateOpen f j)) z * θ z i
    rw [transition_pullbackProjectiveFrame, val_res u _ _ hm, val, complexLocalValue_eq,
      ← localValue_comp f, hproj z, projPoint_localValue_ratio _ _ _ ((hmem i z).mp hi),
      div_mul_cancel₀ _ ((hmem i z).mp hi)]

end Langlands.AbelianScheme.AppellHumbert
