import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementTopology
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # Unimodularity of the subgroups in a Weyl integral -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v d

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R}

section Flow

variable {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (i : D →* G) (hi : Topology.IsEmbedding i) (H : Q.splitPart)
  (hs : ∀ (t : ℝ) (x : D), ∃ y : D, i y = Q.splitFlow H (i x) t)

/-- The action of the split flow on a stable embedded subgroup. -/
def restrictedFlow (t : ℝ) : D ≃ₜ* D where
  toFun x := (hs t x).choose
  invFun x := (hs (-t) x).choose
  left_inv x := hi.injective (by
    rw [(hs (-t) _).choose_spec, (hs t x).choose_spec, ← Q.splitFlow_add,
      neg_add_cancel, Q.splitFlow_zero])
  right_inv x := hi.injective (by
    rw [(hs t _).choose_spec, (hs (-t) x).choose_spec, ← Q.splitFlow_add,
      add_neg_cancel, Q.splitFlow_zero])
  map_mul' x y := hi.injective (by
    rw [(hs t _).choose_spec, map_mul, map_mul, (hs t x).choose_spec, (hs t y).choose_spec]
    simp [ParabolicPair.splitFlow, mul_assoc])
  continuous_toFun := by
    apply hi.isInducing.continuous_iff.mpr
    simp_rw [Function.comp_def, (hs t _).choose_spec]
    exact (continuous_const.mul hi.continuous).mul continuous_const
  continuous_invFun := by
    apply hi.isInducing.continuous_iff.mpr
    simp_rw [Function.comp_def, (hs (-t) _).choose_spec]
    exact (continuous_const.mul hi.continuous).mul continuous_const

include hi hs in
theorem modular_eq_one_of_splitFlow [LocallyCompactSpace D] (x : D)
    (hx : Tendsto (Q.splitFlow H (i x)) atTop (𝓝 1)) :
    modularCharacter x = 1 := by
  let f := restrictedFlow i hi H hs
  have ht : Tendsto (fun t => f t x) atTop (𝓝 1) := by
    rw [hi.tendsto_nhds_iff, map_one]
    have he : i ∘ (fun t => f t x) = Q.splitFlow H (i x) :=
      funext fun t => (hs t x).choose_spec
    rwa [he]
  have hm := (Haar.continuous_modularCharacter_of_locallyCompact.tendsto _).comp ht
  simp only [Function.comp_def, Aubert.General.modularCharacter_continuousMulEquiv, map_one] at hm
  exact tendsto_nhds_unique tendsto_const_nhds hm

end Flow

theorem splitFlow_mem_radical (H : Q.splitPart) (t : ℝ) {n : G} (hn : n ∈ radical Q) :
    Q.splitFlow H n t ∈ radical Q :=
  Q.coverN_id.ge (Q.conj_mem_nilradicalSubgroup (Q.splitPartExp (t • H)).property
    (Q.coverN_id.le hn))

theorem modular_radical [LocallyCompactSpace (radical Q)] (n : radical Q) :
    modularCharacter n = 1 :=
  modular_eq_one_of_splitFlow (radical Q).subtype Topology.IsEmbedding.subtypeVal
    (-Q.regularElement) (fun t x => ⟨⟨_, splitFlow_mem_radical _ t x.property⟩, rfl⟩) n
    (Q.tendsto_splitFlow_neg_regular (Q.coverN_id.le n.property))

variable (w : WeylLift P Q)

theorem modular_intersection [LocallyCompactSpace w.intersection] (n : w.intersection) :
    modularCharacter n = 1 := by
  apply modular_eq_one_of_splitFlow ((radical Q).subtype.comp w.intersection.subtype)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal) (-Q.regularElement) _
    n (Q.tendsto_splitFlow_neg_regular (Q.coverN_id.le n.val.property))
  intro t x
  let y : radical Q := ⟨_, splitFlow_mem_radical (-Q.regularElement) t x.val.property⟩
  refine ⟨⟨y, ?_⟩, rfl⟩
  have hx := x.property
  change w.rep⁻¹ * (x.val : G) * (w.rep⁻¹)⁻¹ ∈ radical P at hx
  change w.rep⁻¹ * Q.splitFlow (-Q.regularElement) (x.val : G) t * (w.rep⁻¹)⁻¹ ∈ radical P
  rw [inv_inv] at hx ⊢
  rw [← w.splitFlow_conj]
  exact splitFlow_mem_radical _ _ hx

theorem modular_complement [LocallyCompactSpace w.complement] (n : w.complement) :
    modularCharacter n = 1 := by
  apply modular_eq_one_of_splitFlow ((radical Q).subtype.comp w.complement.subtype)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal) (-Q.regularElement) _
    n (Q.tendsto_splitFlow_neg_regular (Q.coverN_id.le n.val.property))
  intro t x
  let y : radical Q := ⟨_, splitFlow_mem_radical (-Q.regularElement) t x.val.property⟩
  refine ⟨⟨y, (w.mem_complement y).mpr ?_⟩, rfl⟩
  have hx := (w.mem_complement _).mp x.property
  rw [P.coverNbar_id] at hx ⊢
  change w.rep⁻¹ * Q.splitFlow (-Q.regularElement) (x.val : G) t * w.rep ∈ _
  rw [← w.splitFlow_conj]
  exact P.oppositePair.conj_mem_nilradicalSubgroup
    (P.splitPartExp (t • w.split (-Q.regularElement))).property hx

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
