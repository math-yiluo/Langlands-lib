import Langlands.Endoscopy.GenericIntertwining.InducedStep
import Langlands.Representation.Induction.CompactQuotientCutoff

/-! # A common compact open test for an induced operator -/

noncomputable section

open Topology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.Refinement

open Aubert.General Induction

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {Q L U Y : Subgroup G} {D : OuterParabolic Q L U}
  {S T : Refinement D} {A : SmoothRep.{0,u,v} ℂ S.M} {B : SmoothRep.{0,u,v} ℂ T.M}
  {x : G} {W : Set Y}

/-- The slice at `x * y` takes a prescribed value on `W` and vanishes off `W`. -/
def IsOuterTest (x : G) (W : Set Y) (φ : S.inside A) (f : S.direct A) : Prop :=
  (∀ y ∈ W, S.slice A (x * (y : G)) f = φ) ∧
  (∀ y : Y, y ∉ W → S.slice A (x * (y : G)) f = 0)

/-- The same test set works after applying any induced intertwiner. -/
theorem IsOuterTest.induce {φ : S.inside A} {f : S.direct A}
    (h : IsOuterTest (S := S) (A := A) x W φ f)
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation) :
    IsOuterTest (S := T) (A := B) x W (J φ) (Refinement.induce J f) := by
  constructor
  · intro y hy
    rw [slice_induce, h.1 y hy]
  · intro y hy
    rw [slice_induce, h.2 y hy, map_zero]

/-- In an open quotient chart one can realize any inner section on a compact
open subgroup of the chart domain, as small as desired. -/
theorem exists_outerTest [LocallyCompactSpace Y] (S : Refinement D)
    (A : SmoothRep.{0,u,v} ℂ S.M) (φ : S.inside A)
    (hx : IsOpenEmbedding (fun y : Y => quotientMap Q (x * (y : G))))
    {O : Set Y} (hO : O ∈ 𝓝 (1 : Y)) :
    ∃ W : OpenSubgroup Y, IsCompact (W : Set Y) ∧ (W : Set Y) ⊆ O ∧
      ∃ f : S.direct A, IsOuterTest (S := S) (A := A) x (W : Set Y) φ f := by
  let σ := inducingRepresentation D.split D.closedRadical (S.inside A)
  have hσ : IsSmooth σ :=
    (isSmooth_twist_iff _ _
      (HaarModulus.isOpen_ker_closedHalfCharacter U D.closedRadical Q D.split.le_normalizer)).mpr
      (isSmooth_comp D.split.projection D.continuous (S.inside A).isSmooth)
  let F := (compactLocalSection Q σ hσ x φ Set.univ isOpen_univ (Set.mem_univ _)).val
  have hF : eval Q σ F x = φ := compactLocalSection_apply Q σ hσ x φ Set.univ isOpen_univ _
  have hnh : {y : Y | eval Q σ F (x * (y : G)) = φ} ∈ 𝓝 (1 : Y) := by
    apply IsOpen.mem_nhds
    · exact ((eval_isLocallyConstant Q σ F) {φ}).preimage
        (continuous_const.mul continuous_subtype_val)
    · simpa using hF
  obtain ⟨W, hc, hW⟩ := compactOpenSubgroupBasis Y _ (Filter.inter_mem hO hnh)
  let c (y : Y) := quotientMap Q (x * (y : G))
  let F' := smoothQuotientCutoff Q σ (c '' (W : Set Y)) (hc.image hx.continuous)
    (hx.isOpenMap _ W.isOpen) F
  refine ⟨W, hc, fun y hy => (hW hy).1, (S.expand A).symm F', ?_⟩
  have h (y : Y) : S.slice A (x * (y : G)) ((S.expand A).symm F') =
      eval Q σ F' (x * (y : G)) := by
    change eval Q σ (S.expand A ((S.expand A).symm F')) _ = _
    rw [Representation.Equiv.apply_symm_apply]
  constructor
  · intro y hy
    rw [h, show eval Q σ F' _ = _ from eval_smoothQuotientCutoff Q σ _ _ _ F _,
      ite_eq_left (Set.mem_image_of_mem c hy)]
    exact (hW hy).2
  · intro y hy
    have hn : c y ∉ c '' (W : Set Y) := by
      rintro ⟨z, hz, he⟩
      exact hy (hx.injective he ▸ hz)
    rw [h, show eval Q σ F' _ = _ from eval_smoothQuotientCutoff Q σ _ _ _ F _, ite_eq_right hn]

end Langlands.Endoscopy.GenericIntertwining.Refinement
