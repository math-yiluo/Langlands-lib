import Langlands.Representation.RealReductive.CayleyRelativeDescent

/-! # Relative descent from centralizers in the ambient group -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 2400000

namespace RelativeCorootFamily
variable {S : ParabolicPair R} (F : S.RelativeCorootFamily n)

/-- Simultaneous centralizer of the common split kernel and all coroots
strictly before the indicated index. -/
def prefixCentralizer (j : Fin n) : Set G :=
  {g | (∀ X : S.splitPart, (∀ i, S.splitRestriction F.hS (F.α i) X = 0) →
    R.ad g (X : A) = X) ∧
    ∀ i, i < j → R.ad g ((F.C i).coroot : R.lieAlgebra) = ((F.C i).coroot : R.lieAlgebra)}

/-- Connectedness is required only for proper initial segments. -/
def HasConnectedCentralizers : Prop := ∀ j, ConnectedSpace (F.prefixCentralizer j)

variable (P : ParabolicPair R) (hP : S.IsCorootCoarsening F.hS F.α P)
include hP in
theorem mem_prefixCentralizer_iff (j : Fin n) (g : G) :
    g ∈ F.prefixCentralizer j ↔ g ∈ P.leviSubgroup ∧
      ∀ i, i < j → R.ad g ((F.C i).coroot : R.lieAlgebra) = ((F.C i).coroot : R.lieAlgebra) := by
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h X hx => h X ((hP.2 X).mpr hx)⟩
  exact fun X hX => h ⟨X,hP.1 hX⟩ ((hP.2 _).mp hX)

variable (F : S.RelativeCorootFamily (n+1)) (hp : S.IsCorootCoarsening F.hS F.α P)
include hp in
theorem prefixCentralizer_zero : F.prefixCentralizer 0 = (P.leviSubgroup : Set G) := by
  ext g
  rw [F.mem_prefixCentralizer_iff P hp]
  exact ⟨And.left, fun hg => ⟨hg, fun _ hi => (Fin.not_lt_zero _ hi).elim⟩⟩

include hp in
theorem connectedSpace_zeroLevi (hc : F.HasConnectedCentralizers) :
    ConnectedSpace P.zeroLeviSubgroup := by
  have h := hc 0
  rw [F.prefixCentralizer_zero P hp] at h
  have hs : Function.Surjective P.zeroLeviPart := fun z =>
    ⟨⟨z,P.zeroLeviSubgroup_le_leviSubgroup z.property⟩,P.zeroLeviPart_of_mem z⟩
  exact hs.connectedSpace P.continuous_zeroLeviPart

open private ad_splitPartExp_refinement from Langlands.Representation.RealReductive.ParabolicRefinementLevi
local notation "M₀" => Subgroup.connectedComponentOfOne P.zeroLeviSubgroup
local notation "D" => F.innerFamily P hp

/-- The Levi projection takes each ambient centralizer continuously onto
the corresponding centralizer for the restricted family. -/
theorem innerFamily_hasConnectedCentralizers (hc : F.HasConnectedCentralizers) :
    (D).HasConnectedCentralizers := by
  intro j
  have := F.connectedSpace_zeroLevi P hp hc
  let := hc j
  let f : F.prefixCentralizer j → P.leviSubgroup := fun g =>
    ⟨g,((F.mem_prefixCentralizer_iff P hp j g).mp g.property).1⟩
  let k : F.prefixCentralizer j → M₀ := fun g =>
    ⟨P.zeroLeviPart (f g),by rw [connectedComponentOfOne_eq_top]; trivial⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hk : Continuous k := (P.continuous_zeroLeviPart.comp hf).subtype_mk _
  have hm (g : F.prefixCentralizer j) : k g ∈ (D).prefixCentralizer j := by
    intro i hi
    let H := ((D).C i).corootInSplitPart (P.zeroLeviParabolic S hp.1).componentPair
      (F.innerFamily_splitPart P hp)
    have h : R.ad (f g : G) (H : A) = H := g.property.2 i hi
    rw [← P.zeroLeviPart_mul_splitPartExp (f g), R.ad_mul,
      ad_splitPartExp_refinement P (P.zeroLeviParabolic S hp.1) _ H] at h
    exact h
  let p : F.prefixCentralizer j → (D).prefixCentralizer j := fun g => ⟨k g,hm g⟩
  have hs : Function.Surjective p := by
    intro m
    let z : P.zeroLeviSubgroup := m.val.val
    have hz : (z : G) ∈ F.prefixCentralizer j :=
      (F.mem_prefixCentralizer_iff P hp j z).mpr
        ⟨P.zeroLeviSubgroup_le_leviSubgroup z.property,fun i hi => m.property i hi⟩
    exact ⟨⟨z,hz⟩,Subtype.ext (Subtype.ext (P.zeroLeviPart_of_mem z))⟩
  exact hs.connectedSpace (hk.subtype_mk _)

variable (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- An induction criterion entirely in the original group and coefficient. -/
theorem hasFineInductionSum (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hv : F.HasRelativeParity σ) (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0) (hc : F.HasConnectedCentralizers)
    (hb : F.prefixCentralizer 0 = Set.univ ∨
      Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  obtain ⟨Q,hQ⟩ := S.exists_corootCoarsening F.hS F.α F.C
  have := F.connectedSpace_zeroLevi Q hQ hc
  apply F.hasFineInductionSum_of_coarsening σ ν Q hQ hR hd hν hv hx hn
    (F.innerFamily_hasConnectedCentralizers Q hQ hc)
  refine hb.imp_left fun h => ?_
  rw [F.prefixCentralizer_zero Q hQ] at h
  exact SetLike.coe_injective h

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
