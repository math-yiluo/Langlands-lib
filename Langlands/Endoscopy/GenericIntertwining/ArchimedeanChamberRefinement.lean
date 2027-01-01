import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberComponents
import Langlands.Representation.RealReductive.MinimalRefinementLevi
import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationProof
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariantsInStages

/-! # Lifting compact chamber representatives from the zero Levi -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent

open Langlands.RealReductive ParabolicPair

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B P : ParabolicPair R}

theorem opposite_face (s : B.StandardFace P.oppositePair) : B.oppositePair.StandardFace P where
  splitPart_le := s.splitPart_le
  regular_mem := by
    intro α hα
    rw [B.positiveRoots_oppositePair] at hα
    obtain ⟨β,hβ,rfl⟩ := hα
    let X : B.splitPart := ⟨P.regular, s.splitPart_le P.regular_mem⟩
    have h : 0 ≤ β (-X) := s.regular_mem β hβ
    rw [map_neg] at h
    exact h

theorem minimal_refinement (h : B.IsMinimal) (s : B.StandardFace P.oppositePair) :
    P.IsMinimalRefinement B.oppositePair := by
  refine ⟨h,s.splitPart_le,?_⟩
  exact le_sup_left.trans (le_of_eq ((opposite_face s).nilradical_sup_zeroLevi h))

variable (h : B.IsMinimal) (s : B.StandardFace P.oppositePair)

/-- The inner minimal pair used for the second stage, oriented to induce from
`B.oppositePair`. -/
abbrev innerPair := zeroLeviRefinement (minimal_refinement h s)

private theorem pair_eq {Q Q' : ParabolicPair R} (hs : Q.splitPart = Q'.splitPart)
    (hr : Q.regular = Q'.regular) : Q = Q' := by
  cases Q
  cases Q'
  cases hs
  cases hr
  rfl

theorem inner_opposite :
    (innerPair h s).oppositePair = B.zeroLeviMinimalPair P h s.splitPart_le := by
  refine pair_eq rfl ?_
  change -(-B.regular - P.splitProj (-B.regular)) = B.regular - P.splitProj B.regular
  rw [map_neg, neg_sub, neg_sub_neg]

theorem radical_sup :
    P.oppositePair.nilradical ⊔ (innerPair h s).oppositePair.nilradical = B.nilradical := by
  rw [inner_opposite]
  exact s.nilradical_sup_zeroLevi h

theorem inner_radical_le {m : P.zeroLeviSubgroup}
    (hm : m ∈ (innerPair h s).oppositePair.nilradicalSubgroup) : (m : G) ∈ B.nilradicalSubgroup := by
  suffices (innerPair h s).oppositePair.nilradicalSubgroup ≤
      B.nilradicalSubgroup.comap P.zeroLeviSubgroup.subtype from this hm
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨Y,hY,rfl⟩
  change (P.zeroLevi.exp Y : G) ∈ B.nilradicalSubgroup
  rw [P.coe_zeroLevi_exp]
  exact B.exp_mem_nilradicalSubgroup ((le_sup_right.trans (le_of_eq (radical_sup h s))) hY)

private theorem ambient_compact {z : P.zeroLeviSubgroup} (hk : z ∈ P.zeroLevi.maximalCompact) :
    (z : G) ∈ R.maximalCompact := by
  rw [P.zeroLevi_maximalCompact] at hk
  exact hk

private theorem preserve_split {z : P.zeroLeviSubgroup} (hk : z ∈ P.zeroLevi.maximalCompact)
    (hp : z ∈ (innerPair h s).oppositePair.parabolicSubgroup) {X : A} (hX : X ∈ B.splitPart) :
    R.ad (z : G) X ∈ B.splitPart := by
  have he : P.splitPart ⊔ (innerPair h s).oppositePair.splitPart = B.splitPart :=
    splitPart_sup_zeroLeviRefinement (minimal_refinement h s)
  rw [← he] at hX ⊢
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp hX
  rw [map_add, (P.mem_leviSubgroup.mp z.property.1) _ hY]
  exact Submodule.add_mem_sup hY ((innerPair h s).oppositePair.ad_mem_splitPart hk hp hZ)

private theorem preserve_parabolic {z : P.zeroLeviSubgroup} (hk : z ∈ P.zeroLevi.maximalCompact)
    (hp : z ∈ (innerPair h s).oppositePair.parabolicSubgroup) {X : A}
    (hX : X ∈ B.parabolicSubalgebra) : R.ad (z : G) X ∈ B.parabolicSubalgebra := by
  rw [B.parabolicSubalgebra_eq, ← radical_sup h s] at hX ⊢
  obtain ⟨Y,hY,W,hW,rfl⟩ := Submodule.mem_sup.mp hX
  rw [map_add]
  apply Submodule.add_mem_sup
  · refine ⟨R.ad_mem_lieAlgebra_of_mem _ hY.1, fun T hT => ?_⟩
    have hc := (hY.2 _ (preserve_split h s (P.zeroLevi.maximalCompact.inv_mem hk)
      ((innerPair h s).oppositePair.parabolicSubgroup.inv_mem hp) hT)).eq
    have he := congrArg (R.ad (z : G)) hc
    rw [R.ad_map_mul, R.ad_map_mul, Subgroup.coe_inv, R.ad_ad_inv] at he
    exact he
  · obtain ⟨U,hU,V,hV,rfl⟩ := Submodule.mem_sup.mp hW
    rw [map_add]
    exact Submodule.add_mem_sup
      (P.oppositePair.ad_mem_nilradical_of_mem_compact_parabolic (ambient_compact hk)
        (P.oppositePair.leviSubgroup_le_parabolicSubgroup z.property.1) hU)
      ((innerPair h s).oppositePair.ad_mem_nilradical_of_mem_compact_parabolic hk hp hV)

theorem ambient_parabolic {z : P.zeroLeviSubgroup} (hk : z ∈ P.zeroLevi.maximalCompact)
    (hp : z ∈ (innerPair h s).oppositePair.parabolicSubgroup) : (z : G) ∈ B.parabolicSubgroup := by
  rw [B.mem_parabolicSubgroup]
  apply le_antisymm
  · rintro _ ⟨X,hX,rfl⟩
    exact preserve_parabolic h s hk hp hX
  · exact fun X hX => ⟨_, preserve_parabolic h s (P.zeroLevi.maximalCompact.inv_mem hk)
      ((innerPair h s).oppositePair.parabolicSubgroup.inv_mem hp) hX, R.ad_ad_inv _ _⟩

include h s in
/-- Each component of the zero Levi has a compact representative preserving
the ambient chamber. -/
theorem inner_representative (m : P.zeroLeviSubgroup) :
    ∃ z : P.zeroLeviSubgroup, (z : G) ∈ R.maximalCompact ∧ (z : G) ∈ B.parabolicSubgroup ∧
      z⁻¹ * m ∈ Subgroup.connectedComponentOfOne P.zeroLeviSubgroup := by
  have hm : (innerPair h s).oppositePair.IsMinimal :=
    isMinimal_zeroLeviRefinement (minimal_refinement h s)
  obtain ⟨z,hk,hp,hz⟩ := exists_rep hm m
  exact ⟨z,ambient_compact hk,ambient_parabolic h s hk hp,hz⟩

theorem finite_classes (B : ParabolicPair R) : Finite (G ⧸ flagSubgroup B) := by
  let H := Subgroup.connectedComponentOfOne G
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_of_le (show H ≤ flagSubgroup B from le_sup_left))

include h in
theorem class_representative (i : G ⧸ flagSubgroup B) :
    ∃ z : G, z ∈ R.maximalCompact ∧ z ∈ B.parabolicSubgroup ∧ QuotientGroup.mk z = i := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
  obtain ⟨z,hk,hp,hz⟩ := exists_rep h g
  exact ⟨z,hk,hp,QuotientGroup.eq.mpr (Subgroup.mem_sup_left hz)⟩

include h s in
/-- The component of a Levi argument can be represented by a Levi element
differing from the chosen ambient representative by a minimal zero Levi element. -/
theorem compare_representatives {z : G} (hk : z ∈ R.maximalCompact)
    (hp : z ∈ B.parabolicSubgroup) (m : P.zeroLeviSubgroup)
    (he : (QuotientGroup.mk z : G ⧸ flagSubgroup B) = QuotientGroup.mk (m : G)) :
    ∃ w : P.zeroLeviSubgroup, (w : G) ∈ R.maximalCompact ∧ (w : G) ∈ B.parabolicSubgroup ∧
      z⁻¹ * (w : G) ∈ B.zeroLeviSubgroup ∧
      w⁻¹ * m ∈ Subgroup.connectedComponentOfOne P.zeroLeviSubgroup := by
  obtain ⟨w,hw,hq,hm⟩ := inner_representative h s m
  have ha : (w : G)⁻¹ * (m : G) ∈ Subgroup.connectedComponentOfOne G :=
    (continuous_subtype_val (p := fun x => x ∈ P.zeroLeviSubgroup)).image_connectedComponent_subset
      (1 : P.zeroLeviSubgroup) ⟨w⁻¹ * m,hm,rfl⟩
  have hw' : (QuotientGroup.mk (w : G) : G ⧸ flagSubgroup B) = QuotientGroup.mk (m : G) :=
    QuotientGroup.eq.mpr (Subgroup.mem_sup_left ha)
  exact ⟨w,hw,hq,unique_mod_zeroLevi h (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hk) hw)
    (B.parabolicSubgroup.mul_mem (B.parabolicSubgroup.inv_mem hp) hq)
    (QuotientGroup.eq.mp (he.trans hw'.symm)),hm⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent
