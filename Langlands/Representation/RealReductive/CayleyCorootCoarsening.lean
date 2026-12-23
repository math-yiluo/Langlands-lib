import Langlands.Representation.RealReductive.CayleyFamilyCoarsening
import Langlands.Representation.RealReductive.RealCartanInverseCayleyIteration

/-! # Isolating the split directions of a family of real Cartan roots -/

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (S : ParabolicPair R)
  (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
set_option maxHeartbeats 1400000

/-- The given split component viewed in the Cartan. -/
def splitInCartan : S.splitPart →ₗ[ℝ] h where
  toFun X := ⟨⟨X,S.splitPart_le X.prop⟩, S.splitPart_mem_cartan_of_le hS.le X.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Real part of a Cartan form restricted to the parabolic split component. -/
def splitRestriction (β : h →ₗ[ℝ] ℂ) : Module.Dual ℝ S.splitPart :=
  Complex.reLm.comp (β.comp (S.splitInCartan hS))

variable {β : h →ₗ[ℝ] ℂ} (D : R.RealCartanRootTriple h β)

private theorem positive_mem_splitRestriction :
    (D.positive : A) ∈ S.rootSpace (S.splitRestriction hS β) :=
  S.mem_rootSpace.mpr ⟨D.positive.prop, fun X => congrArg Subtype.val
    (D.positive_bracket (S.splitInCartan hS X))⟩

private theorem triple_positive_ne_zero : (D.positive : A) ≠ 0 := by
  intro hz
  have he := D.bracket
  rw [show D.positive = 0 from Subtype.ext hz, zero_lie] at he
  have hc : D.coroot = 0 := Subtype.ext he.symm
  simpa [hc] using D.coroot_value

include D in
theorem isRoot_splitRestriction : S.IsRoot (S.splitRestriction hS β) := by
  refine ⟨fun he => ?_, (S.rootSpace _).ne_bot_iff.mpr
    ⟨_, S.positive_mem_splitRestriction hS D, triple_positive_ne_zero D⟩⟩
  have hv : S.splitRestriction hS β (D.corootInSplitPart S hS) = 2 := D.coroot_value
  rw [he, LinearMap.zero_apply] at hv
  norm_num at hv

/-- The trace pairing with a coroot has the same kernel as the restricted root. -/
theorem traceForm_coroot_eq_zero_iff (X : S.splitPart) :
    traceForm (D.corootInSplitPart S hS : A) X = 0 ↔ S.splitRestriction hS β X = 0 := by
  have ht : traceForm (D.positive : A) (R.dagger D.positive) ≠ 0 := by
    rw [traceForm_comm]
    exact (R.dagger_isPositive _ (triple_positive_ne_zero D)).ne'
  change traceForm ((D.coroot : R.lieAlgebra) : A) X = 0 ↔ _
  rw [← D.bracket]
  change traceForm ((D.positive : A) * R.dagger D.positive - R.dagger D.positive * D.positive) X = 0 ↔ _
  rw [S.traceForm_commutator_dagger (S.positive_mem_splitRestriction hS D),
    mul_eq_zero, or_iff_left ht]

variable {n : ℕ} (α : Fin n → h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple h (α i))

/-- The outer split part is the common kernel of the chosen roots in the
split part of the initial Cartan. -/
def IsCorootCoarsening (P : ParabolicPair R) : Prop :=
  P.splitPart ≤ S.splitPart ∧ ∀ X : S.splitPart,
    (X : A) ∈ P.splitPart ↔ ∀ i, S.splitRestriction hS (α i) X = 0

include C in
theorem exists_corootCoarsening : ∃ P : ParabolicPair R, S.IsCorootCoarsening hS α P := by
  obtain ⟨H, hs⟩ := S.exists_coarseningAt_of_roots (fun i => S.splitRestriction hS (α i))
    (fun i => S.isRoot_splitRestriction hS (C i))
  exact ⟨_, S.coarseningAt_splitPart_le H, hs⟩

namespace IsCorootCoarsening
variable {S hS α} {P : ParabolicPair R} (hp : S.IsCorootCoarsening hS α P)
include hp

theorem vanishes (i : Fin n) (Z : h) (hz : ((Z : R.lieAlgebra) : A) ∈ P.splitPart) :
    (α i Z).re = 0 := (hp.2 ⟨_,hp.1 hz⟩).mp hz i

theorem splitPart_eq_span : (P.zeroLeviParabolic S hp.1).splitPart =
    Submodule.span ℝ (Set.range fun i => (((C i).coroot : R.lieAlgebra) : A)) := by
  apply S.zeroLeviParabolic_splitPart_eq_span_normals P hp.1 (fun i => (C i).corootInSplitPart S hS)
  intro X
  exact (hp.2 X).trans (forall_congr' fun i => (S.traceForm_coroot_eq_zero_iff hS (C i) X).symm)

theorem innerParameter_eq_zero (ν : S.ComplexDual)
    (hn : ∀ i, ν ((C i).corootInSplitPart S hS) = 0) :
    P.zeroLeviParabolicInnerParameter S hp.1 ν = 0 :=
  S.zeroLeviParabolicInnerParameter_eq_zero_of_span P hp.1
    (fun i => (C i).corootInSplitPart S hS) (hp.splitPart_eq_span C) ν hn

include C in
/-- Simultaneous inverse Cayley transformation exhibits the coarser pair as
cuspidal and gives the relative split rank. -/
theorem cuspidal_and_finrank (hh : R.IsThetaStableCartan h)
    (hr : ∀ i, R.IsRealCartanRoot h (α i))
    (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j)) :
    P.IsCuspidal ∧ Module.finrank ℝ (P.zeroLeviParabolic S hp.1).splitPart = n := by
  obtain ⟨t, ht, -, hs, hd⟩ := exists_iteratedInverseCayleyCartan n hh α C hr ho
  have he : P.splitPart = (t.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype := by
    refine le_antisymm ?_ ?_
    · intro X hx
      let Z := S.splitInCartan hS ⟨X, hp.1 hx⟩
      exact ⟨Z, (hs Z).mpr ⟨Z, rfl, R.mem_pSpace.mpr (P.dagger_eq X hx),
        fun i => hp.vanishes i Z hx⟩, rfl⟩
    · rintro _ ⟨Y, hy, rfl⟩
      obtain ⟨Z, rfl, hz, hzero⟩ := (hs Y).mp hy
      have hm : ((Z : R.lieAlgebra) : A) ∈ S.splitPart := hS.ge ⟨Z, ⟨Z.prop, hz⟩, rfl⟩
      exact (hp.2 ⟨_, hm⟩).mpr hzero
  refine ⟨⟨_, isCartanSubalgebra_zeroLevi_compactPart ht P he, fun _ hX => hX.2⟩, ?_⟩
  have hdim := P.finrank_zeroLeviParabolic_splitPart S hp.1
  have heq : Module.finrank ℝ P.splitPart + n = Module.finrank ℝ S.splitPart := by
    rw [he, hS, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
    exact hd
  omega

end IsCorootCoarsening
end Langlands.RealReductive.ParabolicPair
