import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyTransport
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyModel
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Stabilization.Local.InductionEntriesProof
import Langlands.Stabilization.Local.InductionKernelProof
import Langlands.Stabilization.Local.InductionTraceProof
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties
import Langlands.GroupScheme.Rational.ParabolicDoubleCosetProof

/-! # From orbit traces to the uniform leading terms -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  (C : SourceLevi M L) (D : SourceLevi M N)

private theorem finite_fixed : Finite {i // Fixed C D i} := by
  have : Finite (Cosets C D) :=
    (representedParabolicDoubleCoset F M.G M.D.reductive _ _ _ _
      D.L.incl D.L.levi D.L.parabolic D.L.rational C.L.incl C.L.levi C.L.parabolic C.L.rational).1
  infer_instance

private def diagonal : Transport C C 1 where
  e := Iso.refl _
  f := ContinuousMulEquiv.refl _
  points m := by
    change m = rationalPoints.map (𝟙 L.G) m
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  a := 1
  conjugates m := by rw [one_mul, mul_one]; rfl
  origin := by simp

private theorem diagonal_nonempty : Nonempty {i : {i // Fixed C C i} // Leading C C i.val} := by
  have hf : Fixed C C (project C C 1) := ⟨1, rfl, by simp⟩
  exact ⟨⟨⟨_, hf⟩, 1, rfl, ⟨diagonal C⟩⟩⟩

private theorem strict_empty (h : Lie.dimension N.G < Lie.dimension L.G) :
    IsEmpty {i : {i // Fixed C D i} // Leading C D i.val} := by
  refine ⟨fun i => ?_⟩
  obtain ⟨x, _, ⟨E⟩⟩ := i.property
  exact h.ne (Lie.dimension_eq_of_iso E.e).symm

private theorem representatives :
    ∃ z : {i // Fixed C D i} → rationalPoints M.G,
      (∀ i, project C D (z i) = i.val) ∧
      ∀ i, Leading C D i.val → Nonempty (Transport C D (z i)) := by
  have aux (i : {i // Fixed C D i}) : ∃ x, project C D x = i.val ∧
      (Leading C D i.val → Nonempty (Transport C D x)) := by
    by_cases h : Leading C D i.val
    · obtain ⟨x, hx, he⟩ := h
      exact ⟨x, hx, fun _ => he⟩
    · obtain ⟨x, hx, _⟩ := i.property
      exact ⟨x, hx, fun he => (h he).elim⟩
  choose z hz he using aux
  exact ⟨z, hz, he⟩

private theorem split_sum {J : Type} [Fintype J] (p : J → Prop) (t : J → Dist L)
    (P : Dist L → Prop) (hp : ∀ i, p i → P (t i)) (hn : ∀ i, ¬p i → t i ∈ lower L) :
    ∃ y : Fin (Fintype.card {i // p i}) → Dist L, (∀ j, P (y j)) ∧
      (∑ i, t i) - ∑ j, y j ∈ lower L := by
  let e := (Fintype.equivFin {i // p i}).symm
  refine ⟨fun j => t (e j).val, fun j => hp _ (e j).property, ?_⟩
  rw [Equiv.sum_comp e (fun i => t i.val), ← Fintype.sum_subtype_add_sum_subtype p t,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ => hn _ i.property

variable [CharZero F] {X Y : Chart M}

private theorem induce_series (hM : AdmissibleCharacter M) (S : Series.{u} Y)
    (s : RealTorus Y.lattice) : induce Y.Q (S.τ.imaginaryTwist Y.d s).trace =
      inducingTrace (M := M) S.action s := by
  obtain ⟨R, hR, h⟩ := S.induces
  rw [TemperedOmega.trace_imaginaryTwist]
  apply LinearMap.ext
  intro f
  exact (InductionTrace.inductionTrace TwistedIwasawa.twistedIwasawa
    InductionEntries.inductionEntries InductionKernel.inductionKernel
    Y.Q Y.d S.τ hM Y.character Y.full R S.action hR h s f
    (Y.Q.L.chart.constantTest M.D.ω M.D.continuous f) (fun _ => rfl)).symm

private theorem leading_term (full : FullOrbit.{u}) (conj : ParabolicConjugation.{u})
    (hM : AdmissibleCharacter M) (S : Series.{u} Y) (s : RealTorus Y.lattice)
    (x : rationalPoints M.G) (E : Transport X.Q Y.Q x) (t : Dist X.N)
    (ht : OrbitTrace X.Q Y.Q x (S.τ.imaginaryTwist Y.d s).π S.τ.A.toLinearMap t) :
    t ∈ tempered.{u} X.N ∧ induce X.Q t = inducingTrace (M := M) S.action s := by
  let τ := S.τ.imaginaryTwist Y.d s
  rw [full hM X.Q Y.Q x E τ.π τ.A.toLinearMap τ.admissible τ.intertwines t ht]
  exact ⟨transported_mem_tempered E τ,
    (conj hM X.character Y.character X.Q Y.Q x E τ.π τ.A.toLinearMap τ.admissible
      τ.intertwines).trans (induce_series hM S s)⟩

private theorem lower_term (proper : ProperOrbit.{u}) (hM : AdmissibleCharacter M)
    (hd : Lie.dimension Y.N.G ≤ Lie.dimension X.N.G) (τ : TemperedOmega.{u} Y.N)
    (x : rationalPoints M.G) (hf : Fixed X.Q Y.Q (project X.Q Y.Q x))
    (hn : ¬Leading X.Q Y.Q (project X.Q Y.Q x)) (t : Dist X.N)
    (ht : OrbitTrace X.Q Y.Q x τ.π τ.A.toLinearMap t) : t ∈ lower X.N := by
  rcases proper hM X.character Y.character X.Q Y.Q hd x hf hn τ.π τ.A.toLinearMap
    τ.admissible τ.length τ.intertwines t ht with rfl | h
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span h

/-- The cardinality of the leading subset works for every series and parameter. -/
theorem reduction : Reduction.{u} := by
  intro exp full proper conj F _ _ _ _ _ M hM X Y hd
  have := finite_fixed X.Q Y.Q
  let := Fintype.ofFinite {i // Fixed X.Q Y.Q i}
  refine ⟨Fintype.card {i : {i // Fixed X.Q Y.Q i} // Leading X.Q Y.Q i.val}, ?_, ?_, ?_⟩
  · rintro rfl
    exact Fintype.card_pos_iff.mpr (diagonal_nonempty _)
  · exact fun h => Fintype.card_eq_zero_iff.mpr (strict_empty _ _ h)
  · intro S s
    let τ := S.τ.imaginaryTwist Y.d s
    obtain ⟨z, hz, he⟩ := representatives X.Q Y.Q
    obtain ⟨t, ht, ho⟩ := exp hM X.Q Y.Q τ.π τ.A.toLinearMap τ.admissible τ.length
      τ.intertwines (S.action.ρ s) (S.action.origin s) (S.action.admissible s)
      (series_model S s) z hz
    refine ⟨_, ht, split_sum (fun i => Leading X.Q Y.Q i.val) t
      (fun b => b ∈ tempered.{u} X.N ∧ induce X.Q b = inducingTrace (M := M) S.action s) ?_ ?_⟩
    · intro i hi
      obtain ⟨E⟩ := he i hi
      exact leading_term (X := X) full conj hM S s (z i) E _ (ho i)
    · intro i hi
      exact lower_term (X := X) (Y := Y) proper hM hd τ (z i) (by rw [hz]; exact i.property)
        (by rw [hz]; exact hi) _ (ho i)

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
