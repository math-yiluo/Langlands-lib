import Langlands.Representation.RealReductive.VoganChamberDegrees
import Langlands.Representation.RealReductive.VoganPolarizationLine

/-! # The half-sums in the two lexicographic chambers -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Module
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable (C : VoganCartan R)
local notation "W" => Module.Dual ℂ C.complexLie

theorem positiveRho_apply {S : Set W} (hf : S.Finite) (X : C.complexLie) :
    C.positiveRho S X = (2 : ℂ)⁻¹ * ∑ α ∈ hf.toFinset, α X := by
  rw [positiveRho,finsum_mem_eq_finite_toFinset_sum _ hf,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.sum_apply]

theorem positiveRho_union {S T : Set W} (hd : Disjoint S T) (hs : S.Finite) (ht : T.Finite) :
    C.positiveRho (S ∪ T) = C.positiveRho S + C.positiveRho T := by
  unfold positiveRho
  rw [finsum_mem_union hd hs ht,smul_add]

theorem positiveRho_zero_of_involution {S : Set W} (hf : S.Finite) (X : C.complexLie)
    (f : (W) → W) (hi : Function.Involutive f) (hm : Set.MapsTo f S S)
    (he : ∀ α, f α X = -α X) : C.positiveRho S X = 0 := by
  classical
  rw [C.positiveRho_apply hf]
  suffices ∑ α ∈ hf.toFinset, α X = 0 by rw [this,mul_zero]
  have h (α) (ha : α ∈ hf.toFinset) : f α ∈ hf.toFinset :=
    hf.mem_toFinset.mpr (hm (hf.mem_toFinset.mp ha))
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun α _ => f α) h (fun _ _ _ _ e => hi.injective e)
    (fun β hb => ⟨f β,h β hb,hi β⟩) (fun α _ => (he α).symm)
end VoganCartan

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "p" => γ.splitPositive P hp
local notation "q" => γ.compactDegree
local notation "S" => γ.splitFirst P hp
local notation "T" => γ.compactFirst P hp

/-- The positive split roots retained in the Levi for the compact-first order. -/
def alignedPositive : Set W := (p) ∩ {α : W | (q) α = 0}

theorem compactFirst_eq : (T) = {α : W | (C).IsRoot α ∧ 0 < (q) α} ∪ γ.alignedPositive P hp := by
  ext α
  change (C).IsRoot α ∧ (0 < (q) α ∨ (q) α = 0 ∧ 0 < γ.splitDegree P hp α) ↔
    ((C).IsRoot α ∧ 0 < (q) α) ∨ ((C).IsRoot α ∧ 0 < γ.splitDegree P hp α) ∧ (q) α = 0
  tauto

theorem splitFirst_rho : (C).positiveRho (S) =
    (C).positiveRho (p) + (C).positiveRho γ.imaginaryPositive := by
  rw [γ.splitFirst_eq P hp]
  refine (C).positiveRho_union (Set.disjoint_left.mpr ?_) (γ.finiteRoots.subset fun _ h => h.1)
    (γ.finiteRoots.subset fun _ h => h.1.1)
  intro α ha hb
  exact ha.2.ne' ((γ.imaginary_iff_splitDegree_zero P hp ha.1).mp hb.1)

theorem splitPositive_compact (X : (C).compactLie) :
    (C).positiveRho (p) ((C).ofReal ⟨X,X.2.1⟩) = 0 := by
  have hn (α : W) : (C).thetaWeight (-α) = -(C).thetaWeight α := rfl
  refine (C).positiveRho_zero_of_involution (γ.finiteRoots.subset fun _ h => h.1) _
    (fun α => -(C).thetaWeight α) ?_ ?_ ?_
  · intro α
    simp only [hn,(C).thetaWeight_involutive α,neg_neg]
  · intro α ha
    refine ⟨ha.1.thetaWeight.neg,?_⟩
    rw [map_neg,γ.splitDegree_theta P hp,neg_neg]
    exact ha.2
  · intro α
    rw [LinearMap.neg_apply,(C).thetaWeight_compact]

theorem splitFirst_rho_split (X : (C).splitLie) :
    (C).positiveRho (S) ((C).ofReal ⟨X,X.2.1⟩) = (C).positiveRho (p) ((C).ofReal ⟨X,X.2.1⟩) := by
  have hf : γ.imaginaryPositive.Finite := γ.finiteRoots.subset fun _ h => h.1.1
  rw [γ.splitFirst_rho P hp,LinearMap.add_apply,(C).positiveRho_apply hf,add_eq_left]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ ha => (hf.mem_toFinset.mp ha).1.2 X)

theorem compactFirst_rho_split (X : (C).splitLie) :
    (C).positiveRho (T) ((C).ofReal ⟨X,X.2.1⟩) =
      (C).positiveRho (γ.alignedPositive P hp) ((C).ofReal ⟨X,X.2.1⟩) := by
  let U : Set W := {α : W | (C).IsRoot α ∧ 0 < (q) α}
  have hf : U.Finite := γ.finiteRoots.subset fun _ h => h.1
  have hd : Disjoint U (γ.alignedPositive P hp) := Set.disjoint_left.mpr fun _ h k => h.2.ne' k.2
  have hz : (C).positiveRho U ((C).ofReal ⟨X,X.2.1⟩) = 0 := by
    refine (C).positiveRho_zero_of_involution hf _ (C).thetaWeight (C).thetaWeight_involutive ?_
      (fun α => (C).thetaWeight_split α X)
    intro α ha
    refine ⟨ha.1.thetaWeight,?_⟩
    rw [γ.compactDegree_theta]
    exact ha.2
  rw [γ.compactFirst_eq P hp,(C).positiveRho_union hd hf
    (γ.finiteRoots.subset fun _ h => h.1.1),LinearMap.add_apply,hz,zero_add]

namespace CuspidalPresentation
variable {γ P} (D : CuspidalPresentation.{u,v,w} γ P)

include hp in
theorem imaginaryPositive_rho (Y : D.cartan.complexLie) :
    (C).positiveRho γ.imaginaryPositive (D.inclusion Y) =
      D.cartan.rhoParabolic (γ.weight.comp D.inclusion) Y := by
  classical
  have hf : γ.imaginaryPositive.Finite := γ.finiteRoots.subset fun _ h => h.1.1
  rw [(C).positiveRho_apply hf,D.geometry.rho_apply]
  apply congrArg ((2 : ℂ)⁻¹ * ·)
  symm
  change ∑ β ∈ D.geometry.nilRoots.attach, β.val Y = _
  refine Finset.sum_bij (fun β _ => D.extendWeight β.val) ?_ ?_ ?_ ?_
  · exact fun β _ => hf.mem_toFinset.mpr (D.extend_positive hp (D.geometry.mem_nilRoots.mp β.prop))
  · intro β _ δ _ he
    apply Subtype.ext
    ext1 X
    rw [← D.extendWeight_inclusion β.val X,he,D.extendWeight_inclusion]
  · intro α ha
    have hα := hf.mem_toFinset.mp ha
    let β : D.geometry.nilRoots := ⟨_,D.geometry.mem_nilRoots.mpr (D.restrict_positive hp hα)⟩
    exact ⟨β,Finset.mem_attach _ _,D.extendWeight_restrict hα.1⟩
  · exact fun β _ => (D.extendWeight_inclusion β.val Y).symm

theorem splitFirst_weight_inclusion (Y : D.cartan.complexLie) :
    γ.polarizationWeight (S) (D.inclusion Y) = D.compactInputWeight Y := by
  have hz : (C).positiveRho (p) (D.inclusion Y) = 0 := by
    induction Y using D.cartan.complexLie_induction with
    | mem X =>
      let K : (C).compactLie := ⟨_,D.compactLie.le (Submodule.mem_map_of_mem X.property)⟩
      have he : D.inclusion (D.cartan.ofReal X) = (C).ofReal ⟨K,K.2.1⟩ := Subtype.ext (D.inclusion_eq _)
      rw [he,γ.splitPositive_compact P hp K]
    | zero => rw [map_zero,map_zero]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | smul _ _ hx => rw [map_smul,map_smul,hx,smul_zero]
  rw [polarizationWeight,γ.splitFirst_rho P hp,LinearMap.add_apply,LinearMap.add_apply,hz,
    zero_add,D.imaginaryPositive_rho hp]
  rfl
end CuspidalPresentation
end VoganCharacterData
end Langlands.RealReductive
