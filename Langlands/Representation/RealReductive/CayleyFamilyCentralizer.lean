import Langlands.Representation.RealReductive.CayleyFamilyChamber
import Langlands.Representation.RealReductive.CayleyCentralSplit
import Langlands.Representation.RealReductive.LeviWeylDiscriminant

/-! # Connected centralizers of successive coroots -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2200000

/-- A connected group realizing its full hull does so also when presented
as its identity component. -/
theorem IsConnectedRealPoints.identityComponent [ConnectedSpace G] (hR : R.IsConnectedRealPoints) :
    R.identityComponent.IsConnectedRealPoints := by
  refine ⟨le_antisymm R.identityComponent.range_le ?_,hR.2⟩
  intro u hu
  obtain ⟨g,rfl⟩ := hR.1.ge hu
  exact ⟨⟨g,by rw [connectedComponentOfOne_eq_top]; trivial⟩,rfl⟩

namespace CorootFamily
variable {n : ℕ} (F : R.CorootFamily n)

/-- Simultaneous centralizer of the coroots strictly before index `j`. -/
def prefixCentralizer (j : Fin n) : Set G :=
  {g | ∀ i, i < j → R.ad g ((F.C i).coroot : R.lieAlgebra) = ((F.C i).coroot : R.lieAlgebra)}

/-- Topological connectedness at each proper initial segment, including
the empty segment. The centralizer of the whole family is unrestricted. -/
def HasConnectedCentralizers : Prop := ∀ j, ConnectedSpace (F.prefixCentralizer j)

variable (F : R.CorootFamily (n+1))

theorem connectedSpace (hc : F.HasConnectedCentralizers) : ConnectedSpace G := by
  let := hc 0
  have hs : Function.Surjective (Subtype.val : F.prefixCentralizer 0 → G) :=
    fun g => ⟨⟨g,fun i h => (Fin.not_lt_zero i h).elim⟩,rfl⟩
  exact hs.connectedSpace continuous_subtype_val

variable (F : R.CorootFamily (n+2)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = Submodule.span ℝ ({(((F.C 0).coroot : R.lieAlgebra) : A)} : Set A))
include hQ in
theorem mem_levi_of_prefix {j : Fin (n+1)} {g : G} (hg : g ∈ F.prefixCentralizer j.succ) :
    g ∈ Q.leviSubgroup := by
  intro X hX
  rw [hQ] at hX
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hX
  rw [map_smul, hg 0 (Fin.succ_pos j)]

include hQ in
/-- The zero Levi for the first coroot is a continuous image of the first
centralizer. -/
theorem connectedSpace_zeroLevi (hc : F.HasConnectedCentralizers) :
    ConnectedSpace Q.zeroLeviSubgroup := by
  let := hc (Fin.succ 0)
  let f : F.prefixCentralizer (Fin.succ 0) → Q.leviSubgroup :=
    fun g => ⟨g,F.mem_levi_of_prefix Q hQ g.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hs : Function.Surjective (Q.zeroLeviPart ∘ f) := by
    intro m
    have hm := Q.zeroLeviSubgroup_le_leviSubgroup m.property
    refine ⟨⟨m,?_⟩,Q.zeroLeviPart_of_mem m⟩
    intro i hi
    have he : i = 0 := by
      apply Fin.ext
      change i.val < 0 + 1 at hi
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    apply (Q.mem_leviSubgroup.mp hm)
    rw [hQ]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact hs.connectedSpace (Q.continuous_zeroLeviPart.comp hf)

open private ad_splitPartExp_refinement from Langlands.Representation.RealReductive.ParabolicRefinementLevi

variable (P : ParabolicPair R)
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hle : Q.splitPart ≤ P.splitPart)
local notation "F₁" => F.tail P hP Q hle hQ
local notation "M₀" => Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup

/-- The remaining proper centralizers in the connected zero Levi are images
of the corresponding original centralizers under the Levi projection. -/
theorem tail_hasConnectedCentralizers (hc : F.HasConnectedCentralizers) :
    (F₁).HasConnectedCentralizers := by
  intro j
  have := F.connectedSpace_zeroLevi Q hQ hc
  let := hc j.succ
  let f : F.prefixCentralizer j.succ → Q.leviSubgroup := fun g =>
    ⟨g,F.mem_levi_of_prefix Q hQ g.property⟩
  let k : F.prefixCentralizer j.succ → M₀ := fun g =>
    ⟨Q.zeroLeviPart (f g),by rw [connectedComponentOfOne_eq_top]; trivial⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hk : Continuous k := (Q.continuous_zeroLeviPart.comp hf).subtype_mk _
  have hm (g : F.prefixCentralizer j.succ) : k g ∈ (F₁).prefixCentralizer j := by
    intro i hi
    let H := ((F₁).C i).corootInSplitPart (Q.zeroLeviParabolic P hle).componentPair
      (F.tail_splitPart P hP Q hle hQ)
    have h : R.ad (f g : G) (H : A) = H := g.property i.succ (Fin.succ_lt_succ_iff.mpr hi)
    rw [← Q.zeroLeviPart_mul_splitPartExp (f g), R.ad_mul,
      ad_splitPartExp_refinement Q (Q.zeroLeviParabolic P hle) _ H] at h
    exact h
  let p : F.prefixCentralizer j.succ → (F₁).prefixCentralizer j := fun g => ⟨k g,hm g⟩
  have hs : Function.Surjective p := by
    intro m
    let z : Q.zeroLeviSubgroup := m.val.val
    have hz : (z : G) ∈ F.prefixCentralizer j.succ := by
      intro i hi
      cases i using Fin.cases with
      | zero =>
        apply Q.mem_leviSubgroup.mp (Q.zeroLeviSubgroup_le_leviSubgroup z.property)
        rw [hQ]
        exact Submodule.subset_span (Set.mem_singleton _)
      | succ i => exact m.property i (Fin.succ_lt_succ_iff.mp hi)
    exact ⟨⟨z,hz⟩,Subtype.ext (Subtype.ext (Q.zeroLeviPart_of_mem z))⟩
  exact hs.connectedSpace (hk.subtype_mk _)

end CorootFamily
end Langlands.RealReductive.RealReductiveGroup
