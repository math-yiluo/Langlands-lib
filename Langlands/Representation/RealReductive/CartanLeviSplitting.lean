import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.CartanInducingSum
import Langlands.Representation.RealReductive.ParabolicCartanSum
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Splitting an ambient Cartan at a regular Levi element -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
open Langlands.LinearLieGroup
open scoped Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}

/-- The equivalence of Cartan spaces is addition in the ambient algebra. -/
def IsCartanLeviSplitting (e : (P.splitPart × T) ≃ₗ[ℝ] H) : Prop :=
  ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
    (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)

theorem isRegular_zeroLeviPart (hR : R.IsConnectedRealPoints) {z : P.leviSubgroup}
    (hz : R.IsRegular (z : G)) : P.zeroLevi.IsRegular (P.zeroLeviPart z) := by
  rw [← P.leviGroup_isRegular_iff]
  have hne : |R.weylDiscriminant (z : G)| ≠ 0 := abs_ne_zero.mpr hz
  rw [P.abs_weylDiscriminant_levi hR z] at hne
  exact abs_ne_zero.mp (right_ne_zero_of_mul hne)

private theorem adjoint_zeroLeviInclusion (z : P.leviSubgroup) (X : P.zeroLevi.lieAlgebra) :
    R.adjoint (z : G) (P.zeroLeviInclusion RealReductive.zeroLeviLieAlgebra X) =
      P.zeroLeviInclusion RealReductive.zeroLeviLieAlgebra (P.zeroLevi.adjoint (P.zeroLeviPart z) X) := by
  let Y : P.leviGroup.lieAlgebra := ⟨X,P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi X.2⟩
  have hY : Y ∈ P.leviZeroLie := X.2
  apply Subtype.ext
  exact P.coe_leviGroup_adjoint_of_mem_leviZeroLie z hY

set_option maxHeartbeats 800000 in
/-- The fixed Cartan in the zero Levi splits the ambient Cartan of a regular
Levi element as soon as the ambient Cartan is theta-stable. -/
theorem exists_cartanLeviSplitting (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan H)
    {z : P.leviSubgroup} (hz : R.IsRegular (z : G)) (hf : ∀ X ∈ H, R.adjoint (z : G) X = X) :
    ∃ (T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra) (e : (P.splitPart × T) ≃ₗ[ℝ] H),
      P.zeroLevi.IsThetaStableCartan T ∧ (∀ X ∈ T, P.zeroLevi.adjoint (P.zeroLeviPart z) X = X) ∧
      P.IsCartanLeviSplitting e := by
  have he := R.eq_fixedSubalgebra_of_isRegular_of_le hz hh.1
    (fun X hX => R.mem_fixedSubalgebra.mpr (hf X hX))
  let T := P.zeroLevi.fixedSubalgebra (P.zeroLeviPart z)
  let i := P.zeroLeviInclusion RealReductive.zeroLeviLieAlgebra
  have ht (X : P.zeroLevi.lieAlgebra) : X ∈ T ↔ i X ∈ H := by
    rw [he, R.mem_fixedSubalgebra, P.adjoint_zeroLeviInclusion]
    exact P.zeroLevi.mem_fixedSubalgebra.trans
      ⟨fun h => congrArg i h, fun h => Subtype.ext (congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) h)⟩
  have hθ (X : P.zeroLevi.lieAlgebra) (hX : X ∈ T) : P.zeroLevi.lieCartan X ∈ T := by
    rw [ht]
    change R.lieCartan (i X) ∈ H.toSubmodule
    rw [← hh.2]
    exact Submodule.mem_map_of_mem ((ht X).mp hX)
  have hi := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement
    (connectedRealPointsInnerType _ _ R hR))
  have hT : P.zeroLevi.IsThetaStableCartan T := by
    refine ⟨P.zeroLevi.isCartanSubalgebra_fixedSubalgebra_of_innerType hi
      (P.isRegular_zeroLeviPart hR hz), le_antisymm ?_ ?_⟩
    · rintro _ ⟨X,hX,rfl⟩
      exact hθ X hX
    · intro X hX
      refine ⟨_,hθ X hX,Subtype.ext ?_⟩
      simp only [RealReductiveGroup.coe_lieCartan, map_neg, P.zeroLevi.dagger.apply_apply, neg_neg]
  obtain ⟨L,e,hL,hadd⟩ := P.exists_cartan_sum RealReductive.zeroLeviLieAlgebra T hT
  have hfix : L ≤ R.fixedSubalgebra (z : G) := by
    intro X hX
    obtain ⟨⟨a,t⟩,hxt⟩ := e.surjective ⟨X,hX⟩
    let A : R.lieAlgebra := ⟨a,P.splitPart_le a.property⟩
    have hA : R.adjoint (z : G) A = A := by
      apply Subtype.ext
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact z.property a a.property
    have hxt' : X = A + i t := by
      rw [← show (e (a,t) : R.lieAlgebra) = X from congrArg Subtype.val hxt]
      exact Subtype.ext (hadd a t)
    rw [R.mem_fixedSubalgebra, hxt', map_add, hA, P.adjoint_zeroLeviInclusion,
      P.zeroLevi.mem_fixedSubalgebra.mp t.property]
  have hLH := (R.eq_fixedSubalgebra_of_isRegular_of_le hz hL hfix).trans he.symm
  subst L
  exact ⟨T,e,hT,fun _ hX => P.zeroLevi.mem_fixedSubalgebra.mp hX,hadd⟩

variable {P} {e : (P.splitPart × T) ≃ₗ[ℝ] H}

/-- In a split chart, the exponential is the product of the zero Levi and split factors. -/
theorem IsCartanLeviSplitting.cartanSlice_eq (he : P.IsCartanLeviSplitting e)
    (a : P.splitPart) (t : T) :
    R.cartanSlice H (e (a,t)) = (P.zeroLevi.cartanSlice T t : G) * (P.splitPartExp a : G) := by
  let A : R.lieAlgebra := ⟨a,P.splitPart_le a.property⟩
  let Y := P.zeroLeviLieMap RealReductive.zeroLeviLieAlgebra (t : P.zeroLevi.lieAlgebra)
  have hc : Commute (Y : 𝔸) (A : 𝔸) :=
    (((RealReductive.zeroLeviLieAlgebra 𝔸 G R P _).mp (t : P.zeroLevi.lieAlgebra).property).choose_spec a a.2).1
  have hx : (e (a,t) : R.lieAlgebra) = Y + A := Subtype.ext ((he a t).trans (add_comm _ _))
  unfold RealReductiveGroup.cartanSlice
  rw [hx, R.exp_add_of_commute hc, P.coe_splitPartExp, P.exp_zeroLeviLieMap]

theorem IsCartanLeviSplitting.zeroLeviPart_mul_cartanSlice (he : P.IsCartanLeviSplitting e)
    (z w : P.leviSubgroup) (X : H) (hw : (w : G) = (z : G) * R.cartanSlice H X) :
    P.zeroLeviPart w = P.zeroLeviPart z * P.zeroLevi.cartanSlice T (e.symm X).2 := by
  obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective X
  let m := P.zeroLevi.cartanSlice T t
  let l : P.leviSubgroup := ⟨m, P.zeroLeviSubgroup_le_leviSubgroup m.property⟩
  have hw' : w = z * (l * P.splitPartExp a) := Subtype.ext (hw.trans (by rw [he.cartanSlice_eq]; rfl))
  rw [hw', map_mul, e.symm_apply_apply]
  exact congrArg (P.zeroLeviPart z * ·) (Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem
    (m := l) m.property a))

end Langlands.RealReductive.ParabolicPair
