import Langlands.Stabilization.Local.WeightedPadic.LeadingJacquetCells
import Langlands.Stabilization.Local.WeightedPadic.LeviDoubleCosetProof
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyReduction

/-! # Matching full transporters under change of restricting parabolic -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis Generation
open TraceImage.Graded TraceImage.Graded.Cells InducedSections
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
open private Graded.Cells.finite_fixed from
  Langlands.Stabilization.Local.WeightedPadic.GradedMackeyReduction

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  {C R : SourceLevi M L} {D : SourceLevi M N} {x y : rationalPoints M.G}

private abbrev Index (C : SourceLevi M L) (D : SourceLevi M N) :=
  {i : {i // Fixed C D i} // Leading C D i.val}

private def changeChart (h : SameLevi C R) (E : Transport C D x) : Transport R D x where
  e := E.e
  f := E.f
  points := E.points
  a := E.a
  conjugates m := by rw [R.L.points, ← h.1, ← C.L.points, E.conjugates]
  origin := by rw [← h.2, E.origin]

private theorem proj_mul (C : SourceLevi M L) (D : SourceLevi M N)
    (x : rationalPoints M.G) (m : rationalPoints N.G) :
    project C D (D.L.chart.i m * x) = project C D x := by
  have hm : D.L.chart.i m ∈ parabolic D := by
    rw [D.L.points]
    exact (decomp D).levi_le (leviEquiv D m).property
  exact DoubleCoset.mk_mem_mul (H := parabolic D) (K := parabolic C) ⟨_, hm⟩ x

private theorem transport_fixed (E : Transport C D x) : Fixed C D (project C D x) := by
  refine ⟨x, rfl, ?_⟩
  have he : D.L.z * rationalPoints.mapEquiv M.α x * C.L.z⁻¹ = D.L.chart.i E.a⁻¹ * x := by
    rw [map_inv, eq_inv_mul_iff_mul_eq]
    rw [← mul_assoc, mul_inv_eq_iff_eq_mul, E.origin, ← mul_assoc]
  rw [he, proj_mul]

private def indexOf (E : Transport C D x) : Index C D :=
  ⟨⟨_, transport_fixed E⟩, x, rfl, ⟨E⟩⟩

variable [CharZero F]

private theorem index_eq (E : Transport C D x) (T : Transport C D y) (R : SourceLevi M L)
    (h : project C D x = project C D y) : project R D x = project R D y := by
  obtain ⟨m, hm⟩ := leviDoubleCoset C D x y E T h
  rw [hm, proj_mul]

/-- The same family of representatives parametrizes both leading subsets. -/
private theorem bijective_indices (h : SameLevi C R) (z : Index C D → rationalPoints M.G)
    (hz : ∀ i, project C D (z i) = i.val.val) (E : ∀ i, Transport C D (z i)) :
    Function.Bijective (fun i => indexOf (changeChart h (E i))) := by
  constructor
  · intro i j hij
    have hp : project R D (z i) = project R D (z j) :=
      congrArg (fun t : Index R D => t.val.val) hij
    apply Subtype.ext
    apply Subtype.ext
    rw [← hz, ← hz]
    exact index_eq (changeChart h (E i)) (changeChart h (E j)) C hp
  intro i
  obtain ⟨y, hy, ⟨T⟩⟩ := i.property
  let U := changeChart (R := C) (C := R) ⟨h.1.symm, h.2.symm⟩ T
  refine ⟨indexOf U, Subtype.ext (Subtype.ext ?_)⟩
  exact (index_eq (E (indexOf U)) U R (hz (indexOf U))).trans hy

omit [CharZero F] in
private theorem extend_reps {I : Type} (z : I → rationalPoints M.G)
    (e : I ≃ Index R D) (he : ∀ i, project R D (z i) = (e i).val.val) :
    ∃ w : {i // Fixed R D i} → rationalPoints M.G,
      (∀ i, project R D (w i) = i.val) ∧ (∀ i, w (e i).val = z i) := by
  let w (i : {i // Fixed R D i}) := if h : Leading R D i.val then z (e.symm ⟨i, h⟩)
    else i.property.choose
  refine ⟨w, ?_, ?_⟩
  · intro i
    dsimp only [w]
    split
    · rw [he, e.apply_symm_apply]
    · exact i.property.choose_spec.1
  intro i
  dsimp only [w]
  rw [dite_eq_left (e i).property]
  exact congrArg z (e.symm_apply_apply i)

variable {Y : Chart M}

private def leadingTrace (τ : TemperedOmega.{u} N) (E : Transport C D x) : Dist L :=
  transported C D x τ.π τ.A.toLinearMap E τ.admissible

/-- Expand one Jacquet trace, with the leading sum indexed by representatives
chosen for another restricting parabolic. -/
private theorem common_sum (exp : Expansion.{u}) (full : FullOrbit.{u})
    (proper : ProperOrbit.{u}) (hM : AdmissibleCharacter M) (hL : AdmissibleCharacter L)
    (hd : Lie.dimension Y.N.G ≤ Lie.dimension L.G) (S : Series.{u} Y)
    (s : RealTorus Y.lattice) (h : SameLevi C R) [Fintype (Index C Y.Q)]
    (z : Index C Y.Q → rationalPoints M.G) (hz : ∀ i, project C Y.Q (z i) = i.val.val)
    (E : ∀ i, Transport C Y.Q (z i)) :
    ∃ t, IsJacquetTrace R (S.action.ρ s) (S.action.origin s) t ∧
      t - ∑ i, leadingTrace (S.τ.imaginaryTwist Y.d s) (E i) ∈ lower L := by
  have := Graded.Cells.finite_fixed R Y.Q
  let := Fintype.ofFinite {i // Fixed R Y.Q i}
  let e := Equiv.ofBijective _ (bijective_indices h z hz E)
  obtain ⟨w, hw, hwe⟩ := extend_reps z e (fun i => rfl)
  let τ := S.τ.imaginaryTwist Y.d s
  obtain ⟨t, ht, ho⟩ := exp hM R Y.Q τ.π τ.A.toLinearMap τ.admissible τ.length
    τ.intertwines (S.action.ρ s) (S.action.origin s) (S.action.admissible s)
    (series_model S s) w hw
  refine ⟨_, ht, ?_⟩
  have hsum : (∑ i : Index R Y.Q, t i.val) = ∑ i, leadingTrace τ (E i) := by
    rw [← Equiv.sum_comp e (fun i => t i.val)]
    apply Finset.sum_congr rfl
    intro i _
    have hi := ho (e i).val
    rw [hwe] at hi
    exact full hM R Y.Q _ (changeChart h (E i)) τ.π τ.A.toLinearMap τ.admissible
      τ.intertwines _ hi
  change (∑ i, t i) - ∑ i, leadingTrace τ (E i) ∈ lower L
  rw [← hsum, ← Fintype.sum_subtype_add_sum_subtype (fun i => Leading R Y.Q i.val) t,
    add_sub_cancel_left]
  apply Submodule.sum_mem
  rintro ⟨i, hi⟩ _
  rcases proper hM hL Y.character R Y.Q hd (w i) (by rw [hw]; exact i.property)
      (by rw [hw]; exact hi) τ.π τ.A.toLinearMap τ.admissible τ.length τ.intertwines _ (ho i)
    with he | hl
  · exact he.symm ▸ Submodule.zero_mem _
  · exact Submodule.subset_span hl

/-- The two leading sums cancel, so the difference belongs to the lower span. -/
theorem leadingReduction : LeadingReduction.{u} := by
  intro exp full proper F _ _ _ _ _ M L hM hL C R h Y hd S s
  have := Graded.Cells.finite_fixed C Y.Q
  let := Fintype.ofFinite {i // Fixed C Y.Q i}
  have reps (i : Index C Y.Q) : ∃ x, project C Y.Q x = i.val.val ∧
      Nonempty (Transport C Y.Q x) := i.property
  choose z hz hE using reps
  let E (i : Index C Y.Q) := Classical.choice (hE i)
  obtain ⟨t, ht, h₁⟩ := common_sum exp full proper hM hL hd S s
    (R := C) (C := C) ⟨rfl, rfl⟩ z hz E
  obtain ⟨v, hv, h₂⟩ := common_sum exp full proper hM hL hd S s h z hz E
  refine ⟨t, v, ht, hv, ?_⟩
  simpa only [sub_sub_sub_cancel_right] using (lower L).sub_mem h₁ h₂

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
