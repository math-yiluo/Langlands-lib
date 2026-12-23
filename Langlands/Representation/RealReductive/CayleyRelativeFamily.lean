import Langlands.Representation.RealReductive.CayleyCorootCoarsening

/-! # Real coroot families relative to the outer split component -/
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
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (S : ParabolicPair R) {n : ℕ}
set_option maxHeartbeats 2400000

/-- Test a Cartan form on the common split kernel before choosing a coarser parabolic. -/
def VanishesOnSplitKernel {h : LieSubalgebra ℝ R.lieAlgebra}
    (α : Fin n → h →ₗ[ℝ] ℂ) (γ : h →ₗ[ℝ] ℂ) : Prop :=
  ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ S.splitPart → (∀ i, (α i Z).re = 0) → γ Z = 0

/-- A strongly orthogonal real family covering those roots singular at a
compact vector which vanish on the common split kernel. -/
structure RelativeCorootFamily (n : ℕ) where
  h : LieSubalgebra ℝ R.lieAlgebra
  hh : R.IsThetaStableCartan h
  hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype
  α : Fin n → h →ₗ[ℝ] ℂ
  C : ∀ i, R.RealCartanRootTriple h (α i)
  hr : ∀ i, R.IsRealCartanRoot h (α i)
  ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j)
  X : h
  hx : (X : R.lieAlgebra) ∈ R.realKAlgebra
  hcov : ∀ γ, R.IsCartanRoot h γ → γ X = 0 → S.VanishesOnSplitKernel α γ →
    ∃ i, γ = α i ∨ γ = -α i

namespace RelativeCorootFamily
variable {S} (F : S.RelativeCorootFamily n) (P : ParabolicPair R)
  (hp : S.IsCorootCoarsening F.hS F.α P)

/-- Only roots of the relative Levi enter the parity count. -/
def relativeParitySign (i : Fin n) : ℂ :=
  -((-1 : ℂ) ^ ({γ ∈ (F.C i).negativeCorootRoots | S.VanishesOnSplitKernel F.α γ}.ncard / 4))

include hp in
theorem vanishes_iff (γ : F.h →ₗ[ℝ] ℂ) : S.VanishesOnSplitKernel F.α γ ↔
    ∀ Z : F.h, ((Z : R.lieAlgebra) : A) ∈ P.splitPart → γ Z = 0 := by
  refine ⟨fun h Z hz => h Z (hp.1 hz) (fun i => hp.vanishes i Z hz), ?_⟩
  exact fun h Z hz hi => h Z ((hp.2 ⟨_,hz⟩).mpr hi)

include hp in
theorem vanishes (i : Fin n) (Z : F.h) (hz : ((Z : R.lieAlgebra) : A) ∈ P.splitPart) :
    F.α i Z = 0 := Complex.ext (hp.vanishes i Z hz) ((F.hr i).2 Z)

local notation "M" => P.zeroLevi.identityComponent
local notation "T" => P.partialLeviCartan F.h
local notation "ι" => P.partialLeviCartanInclusion F.h
local notation "p" => P.partialLeviProjection F.hh (le_trans (And.left hp) (Eq.le F.hS))

/-- The compact parameter vector is unchanged by projection to the relative Cartan. -/
theorem inclusion_projection_X : ι (p F.X) = F.X := by
  obtain ⟨Y,hy⟩ := P.exists_partialLeviCartanInclusion_eq F.hh S F.hS hp.1 F.X F.hx
  rw [← hy, P.partialLeviProjection_inclusion]

theorem covers_relativeCartan (δ : T →ₗ[ℝ] ℂ) (hd : (M).IsCartanRoot T δ) (hz : δ (p F.X) = 0) :
    ∃ i, δ = (F.α i).comp ι ∨ δ = -(F.α i).comp ι := by
  have hv : S.VanishesOnSplitKernel F.α (δ.comp p) := by
    refine (F.vanishes_iff P hp _).mpr fun Z hZ => ?_
    rw [LinearMap.comp_apply, P.partialLeviProjection_split F.hh (hp.1.trans F.hS.le) Z hZ, map_zero]
  obtain ⟨i,hi⟩ := F.hcov (δ.comp p)
    (P.isCartanRoot_partialLeviExtension F.hh (hp.1.trans F.hS.le) hd) hz hv
  have he := P.restriction_partialLeviExtension F.hh (hp.1.trans F.hS.le) δ
  refine ⟨i,?_⟩
  rcases hi with hi|hi
  · exact Or.inl (he.symm.trans (congrArg (fun γ : F.h →ₗ[ℝ] ℂ => γ.comp ι) hi))
  · exact Or.inr (he.symm.trans (congrArg (fun γ : F.h →ₗ[ℝ] ℂ => γ.comp ι) hi))

/-- On the connected zero Levi the relative family becomes a full coroot family. -/
def innerFamily : (M).CorootFamily n where
  h := T
  hh := P.isThetaStableCartan_partialLeviCartan F.hh (hp.1.trans F.hS.le)
  hd := by
    have hs := P.componentPair_splitPart_partialLeviCartan S F.hS hp.1
    have hd := (hp.cuspidal_and_finrank F.C F.hh F.hr F.ho).2
    change Module.finrank ℝ (P.zeroLeviParabolic S hp.1).componentPair.splitPart = n at hd
    rw [hs, Submodule.finrank_map_subtype_eq] at hd
    exact hd
  α i := (F.α i).comp ι
  C i := (F.C i).partialLeviTriple F.hh P (hp.1.trans F.hS.le) (hp.vanishes i)
  hr i := (F.C i).isRealCartanRoot_partialLevi F.hh P (hp.1.trans F.hS.le)
    (hp.vanishes i) (F.hr i)
  ho := fun i j hij => P.stronglyOrthogonal_partialLevi F.hh (hp.1.trans F.hS.le)
    (F.vanishes P hp i) (F.vanishes P hp j) (F.ho hij)
  X := p F.X
  hx := by
    have hx := F.hx
    rw [← F.inclusion_projection_X P hp] at hx
    exact (M).mem_realKAlgebra.mpr (R.mem_realKAlgebra.mp hx)
  hcov := F.covers_relativeCartan P hp

theorem innerFamily_splitPart :
    (P.zeroLeviParabolic S hp.1).componentPair.splitPart =
      ((F.innerFamily P hp).h.toSubmodule ⊓ (M).pSpace).map (M).lieAlgebra.toSubmodule.subtype :=
  P.componentPair_splitPart_partialLeviCartan S F.hS hp.1

theorem innerFamily_X : (((F.innerFamily P hp).X : (M).lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) :=
  congrArg (fun Z : F.h => ((Z : R.lieAlgebra) : A)) (F.inclusion_projection_X P hp)

theorem innerFamily_corootSign (i : Fin n) :
    ((((F.innerFamily P hp).C i).corootSign : P.zeroLeviSubgroup) : G) = (F.C i).corootSign :=
  (F.C i).corootSign_partialLeviTriple F.hh P (hp.1.trans F.hS.le) (hp.vanishes i)

theorem innerFamily_corootParitySign (i : Fin n) :
    ((F.innerFamily P hp).C i).corootParitySign = F.relativeParitySign i := by
  have he := P.ncard_negativeCorootRoots_partialLevi F.hh (hp.1.trans F.hS.le) (F.C i) (hp.vanishes i)
  have hs : {γ ∈ (F.C i).negativeCorootRoots | S.VanishesOnSplitKernel F.α γ} =
      {γ ∈ (F.C i).negativeCorootRoots | ∀ Z : F.h, ((Z : R.lieAlgebra) : A) ∈ P.splitPart → γ Z = 0} :=
    Set.ext fun γ => and_congr_right fun _ => F.vanishes_iff P hp γ
  unfold relativeParitySign RealCartanRootTriple.corootParitySign
  rw [hs, ← he]
  rfl

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
