import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-! # The Lie centralizer of a maximal commutative subspace of `𝔨` -/

noncomputable section

open Langlands.LinearLieGroup

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {T : Submodule ℝ A}

/-- A maximal commutative subspace of the realized compact Lie algebra, viewed in `𝔤`. -/
def compactCommutativeLieSubalgebra (hT : IsMaximalCommutative R.compactLieAlgebra T) :
    LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := T.comap R.lieAlgebra.toSubmodule.subtype
  lie_mem' {X Y} hX hY := by
    change (X : A) * (Y : A) - (Y : A) * (X : A) ∈ T
    rw [sub_eq_zero.mpr (hT.commute (X : A) hX (Y : A) hY).eq]
    exact T.zero_mem

@[simp] theorem mem_compactCommutativeLieSubalgebra
    (hT : IsMaximalCommutative R.compactLieAlgebra T) (X : R.lieAlgebra) :
    X ∈ R.compactCommutativeLieSubalgebra hT ↔ (X : A) ∈ T :=
  Iff.rfl

theorem compactCommutativeLieSubalgebra_le_realKAlgebra
    (hT : IsMaximalCommutative R.compactLieAlgebra T) :
    R.compactCommutativeLieSubalgebra hT ≤ R.realKAlgebra := by
  intro X hX
  have h := hT.le ((R.mem_compactCommutativeLieSubalgebra hT X).mp hX)
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at h
  obtain ⟨Y, hY, he⟩ := h
  exact (Subtype.ext he : Y = X) ▸ hY

private theorem compactCommutativeLieSubalgebra_lie_eq_zero
    (hT : IsMaximalCommutative R.compactLieAlgebra T)
    {X Y : R.lieAlgebra} (hX : X ∈ R.compactCommutativeLieSubalgebra hT)
    (hY : Y ∈ R.compactCommutativeLieSubalgebra hT) : ⁅X, Y⁆ = 0 :=
  Subtype.ext (sub_eq_zero.mpr (hT.commute (X : A) hX (Y : A) hY).eq)

/-- The centralizer of a maximal commutative subspace of `𝔨` is the direct sum of that
subspace and its centralizer in `𝔭`. -/
theorem lieSubalgebraCentralizer_eq_sup_compactCommutative
    (hT : IsMaximalCommutative R.compactLieAlgebra T) :
    let t := R.compactCommutativeLieSubalgebra hT
    let C := (R.lieSubalgebraCentralizer t).toSubmodule
    C = t.toSubmodule ⊔ (C ⊓ R.pSpace) ∧ Disjoint t.toSubmodule (C ⊓ R.pSpace) := by
  let t := R.compactCommutativeLieSubalgebra hT
  let C := (R.lieSubalgebraCentralizer t).toSubmodule
  have htk : t ≤ R.realKAlgebra := R.compactCommutativeLieSubalgebra_le_realKAlgebra hT
  have htC : t.toSubmodule ≤ C := fun _ hX =>
    R.mem_lieSubalgebraCentralizer.mpr fun _ hY =>
      R.compactCommutativeLieSubalgebra_lie_eq_zero hT hY hX
  have hd {X : R.lieAlgebra} (hX : X ∈ C) : R.daggerLie X ∈ C := by
    apply R.mem_lieSubalgebraCentralizer.mpr
    intro Y hY
    have hYd : R.daggerLie Y = -Y := Subtype.ext (R.mem_realKAlgebra.mp (htk hY))
    have h := congrArg R.daggerLie (R.mem_lieSubalgebraCentralizer.mp hX Y hY)
    rwa [R.daggerLie_lie, hYd, map_zero, lie_neg, lie_skew] at h
  refine ⟨le_antisymm ?_ (sup_le htC inf_le_left),
    R.isCompl_realKAlgebra_pSpace.disjoint.mono htk inf_le_right⟩
  intro X hX
  let Xk := (2⁻¹ : ℝ) • (X - R.daggerLie X)
  let Xp := (2⁻¹ : ℝ) • (X + R.daggerLie X)
  have hInvol : R.daggerLie (R.daggerLie X) = X :=
    Subtype.ext (R.dagger.apply_apply (X : A))
  have hXk : Xk ∈ R.realKAlgebra := by
    apply R.mem_realKAlgebra.mpr
    change ((R.daggerLie Xk : R.lieAlgebra) : A) = ((-Xk : R.lieAlgebra) : A)
    apply congrArg Subtype.val
    dsimp only [Xk]
    rw [map_smul, map_sub, hInvol, ← smul_neg, neg_sub]
  have hXp : Xp ∈ R.pSpace := by
    apply R.mem_pSpace.mpr
    change ((R.daggerLie Xp : R.lieAlgebra) : A) = (Xp : A)
    apply congrArg Subtype.val
    dsimp only [Xp]
    rw [map_smul, map_add, hInvol, add_comm (R.daggerLie X) X]
  have hXkC : Xk ∈ C := C.smul_mem _ (C.sub_mem hX (hd hX))
  have hXkT : Xk ∈ t := by
    apply hT.maximal (Xk : A)
    · rw [R.compactLieAlgebra_eq_map_realKAlgebra]
      exact ⟨Xk, hXk, rfl⟩
    · intro Y hY
      have hYk := hT.le hY
      rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hYk
      obtain ⟨Z, _, rfl⟩ := hYk
      have hz := R.mem_lieSubalgebraCentralizer.mp hXkC Z hY
      exact (sub_eq_zero.mp (congrArg (fun V : R.lieAlgebra => (V : A)) hz)).symm
  refine Submodule.mem_sup.mpr ⟨Xk, hXkT, Xp, ⟨C.smul_mem _ (C.add_mem hX (hd hX)), hXp⟩, ?_⟩
  dsimp only [Xk, Xp]
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ X, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- If the `𝔭`-centralizer is zero, the maximal commutative subspace is a compact Cartan
subalgebra of `𝔤`. -/
theorem isCompactCartan_of_maximalCommutative_of_inf_pSpace_eq_bot
    (hT : IsMaximalCommutative R.compactLieAlgebra T)
    (hC : (R.lieSubalgebraCentralizer (R.compactCommutativeLieSubalgebra hT)).toSubmodule ⊓
      R.pSpace = ⊥) :
    R.IsCompactCartan (R.compactCommutativeLieSubalgebra hT) := by
  let t := R.compactCommutativeLieSubalgebra hT
  have htk : t ≤ R.realKAlgebra := R.compactCommutativeLieSubalgebra_le_realKAlgebra hT
  have hD (X : R.lieAlgebra) (hX : X ∈ t) : R.daggerLie X ∈ t := by
    have h : R.daggerLie X = -X := Subtype.ext (R.mem_realKAlgebra.mp (htk hX))
    rw [h]
    exact t.neg_mem hX
  obtain ⟨h, hh, hth⟩ := R.exists_cartan_of_abelian_of_dagger_stable
    (h := t) (fun _ hX _ hY => R.compactCommutativeLieSubalgebra_lie_eq_zero hT hX hY) hD
  have heq : (R.lieSubalgebraCentralizer t).toSubmodule = t.toSubmodule := by
    simpa only [hC, sup_bot_eq] using (R.lieSubalgebraCentralizer_eq_sup_compactCommutative hT).1
  have hht : h ≤ t := by
    intro X hX
    have hXC : X ∈ R.lieSubalgebraCentralizer t := R.mem_lieSubalgebraCentralizer.mpr fun Y hY =>
      Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan hh (hth hY) hX).eq)
    change X ∈ (R.lieSubalgebraCentralizer t).toSubmodule at hXC
    rwa [heq] at hXC
  have hEq : h = t := le_antisymm hht hth
  rw [hEq] at hh
  exact ⟨hh, htk⟩

end Langlands.RealReductive.RealReductiveGroup
