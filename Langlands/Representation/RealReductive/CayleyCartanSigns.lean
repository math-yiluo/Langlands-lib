import Langlands.Representation.RealReductive.CayleyFixedDirections
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Mathlib.Algebra.Module.ZMod

/-! # Real root signs on the compact part of a Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup RealCartanRootTriple
open private tmul_one_positive_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed
open private adjoint_daggerLie_of_mem_maximalCompact from
  Langlands.Representation.RealReductive.RealCartanRootReflection
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
  (F : S.RelativeCorootFamily n)
set_option maxHeartbeats 2300000
local notation "T" => R.cartanCompactPart F.h

/-- The real root character restricted to the compact part of the initial Cartan. -/
def compactRootValue (i : Fin n) : T →* ℂˣ :=
  (R.cartanRootCharacter F.h (F.α i)).comp (Subgroup.inclusion inf_le_left)

theorem compactRootValue_eq (b : T) (i : Fin n) :
    F.compactRootValue i b = 1 ∨ F.compactRootValue i b = -1 := by
  let z := (F.compactRootValue i b : ℂ)
  have hi : z.im = 0 := cartanRootCharacter_im_eq_zero_of_real F.hh (F.hr i) ⟨b,b.property.1⟩
  have hn : ‖z‖ = 1 := R.norm_cartanRootCharacter_compactPart (F.α i) b
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  have hr : |z.re| = 1 := by rw [← Real.norm_eq_abs,← Complex.norm_real,he,hn]
  rcases eq_or_eq_neg_of_abs_eq hr with h|h
  · left
    apply Units.ext
    exact he.symm.trans (by rw [h]; simp)
  · right
    apply Units.ext
    exact he.symm.trans (by rw [h]; simp)

/-- Binary coordinates, with a one for each negative character value. -/
def compactSigns : T →* Multiplicative (Fin n → ZMod 2) where
  toFun b := Multiplicative.ofAdd fun i => if F.compactRootValue i b = 1 then 0 else 1
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change (if F.compactRootValue i 1 = 1 then (0 : ZMod 2) else 1) = 0
    simp
  map_mul' b c := by
    apply Multiplicative.toAdd.injective
    funext i
    change (if F.compactRootValue i (b*c) = 1 then (0 : ZMod 2) else 1) =
      (if F.compactRootValue i b = 1 then 0 else 1) + (if F.compactRootValue i c = 1 then 0 else 1)
    rw [map_mul]
    have hn : (-1 : ℂˣ) ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num at hv
    rcases F.compactRootValue_eq b i with h|h <;> rcases F.compactRootValue_eq c i with k|k <;>
      simp [h,k,hn]
    decide

theorem compactSigns_apply (b : T) (i : Fin n) :
    (F.compactSigns b).toAdd i = 0 ↔ F.compactRootValue i b = 1 := by
  change (if F.compactRootValue i b = 1 then (0 : ZMod 2) else 1) = 0 ↔ _
  simp

theorem compactSigns_adjoint (b : T) (i : Fin n) :
    R.adjoint ((b : R.zeroGroup) : G) (F.C i).compactDirection =
      if (F.compactSigns b).toAdd i = 0 then (F.C i).compactDirection else -(F.C i).compactDirection := by
  let g := ((b : R.zeroGroup) : G)
  have hk : g ∈ R.maximalCompact := b.property.2
  have h := complexAdjoint_eq_cartanRootCharacter_smul F.hh (F.hr i).1 ⟨b,b.property.1⟩
    (tmul_one_positive_mem_rootSpace (F.C i) (F.hr i))
  rw [R.complexAdjoint_tmul] at h
  change (1 : ℂ) ⊗ₜ[ℝ] R.adjoint g (F.C i).positive =
    (F.compactRootValue i b : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (F.C i).positive) at h
  rw [compactDirection,map_sub,adjoint_daggerLie_of_mem_maximalCompact hk]
  rcases F.compactRootValue_eq b i with he|he
  · rw [ite_eq_left ((F.compactSigns_apply b i).mpr he)]
    have hp : R.adjoint g (F.C i).positive = (F.C i).positive := by
      simpa [he] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
    rw [hp]
  · have hn : F.compactRootValue i b ≠ 1 := by rw [he]; intro h; have hv := congrArg Units.val h; norm_num at hv
    have hp : R.adjoint g (F.C i).positive = -(F.C i).positive := by
      simpa [he] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
    rw [ite_eq_right (mt (F.compactSigns_apply b i).mp hn),hp,map_neg,neg_sub_neg,neg_sub]

theorem fixesDirections_of_mem_ker (b : T) (hb : b ∈ F.compactSigns.ker) :
    F.FixesDirections ((b : R.zeroGroup) : G) := by
  refine ⟨fun Z _ => ?_,fun j => ?_⟩
  · rw [R.ad_apply,← R.coe_adjoint_apply,b.property.1 Z Z.property]
  · have he := F.compactSigns_adjoint b j
    rw [MonoidHom.mem_ker.mp hb,ite_eq_left (by rfl)] at he
    rw [R.ad_apply,← R.coe_adjoint_apply,he]

/-- The number of Cartan components remaining after quotienting by the
center divides the size of the image of the simultaneous root signs. -/
theorem centralComponentIndex_dvd_card_compactSigns (P : ParabolicPair R)
    (hp : S.IsCorootCoarsening F.hS F.α P) (hR : R.IsConnectedRealPoints) :
    centralComponentIndex (F.cartanComponents P hp.1) ∣ Nat.card F.compactSigns.range := by
  obtain ⟨e,he⟩ := S.exists_zeroLeviCartanGroup_equiv RealReductive.zeroLeviLieAlgebra F.hh F.hS
  rw [centralComponentIndex,cartanComponents,Subgroup.relIndex_sup_left,← Subgroup.relIndex_comap,
    ← Subgroup.index_ker,← F.compactSigns.ker.index_comap_of_surjective
      (f := e.toMulEquiv.toMonoidHom) e.surjective]
  apply Subgroup.index_dvd_of_le
  intro b hb
  apply F.mem_sup_center_of_fixesDirections P hp hR
  exact (congrArg F.FixesDirections (he b)).mpr (F.fixesDirections_of_mem_ker (e b) hb)

/-- A numerical test on the original Cartan suffices for the lift. -/
theorem hasCayleyDecomposition_of_compactSigns
    {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1))
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity ρ)
    (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hf : ∀ i g, ¬ F.IsSingleFlip i g)
    (hb : P.leviSubgroup = ⊤ ∨ (Module.finrank ℂ (S.normalizedInduction ρ ν).commutant - 1) *
        Nat.card F.compactSigns.range < 2 ^ (n+1)) : S.HasCayleyDecomposition ρ ν := by
  apply F.hasCayleyDecomposition_of_cartanComponents ρ ν P hp hR hd hν hv hx hn hf
  exact hb.imp_right fun h => lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.le_of_dvd Nat.card_pos (F.centralComponentIndex_dvd_card_compactSigns P hp hR))) h

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
