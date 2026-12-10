import Langlands.Representation.Jacquet.IwahoriOrderedDiagonalCompression
import Langlands.Representation.Jacquet.PrincipalLevelBorelStableImage
import Langlands.Representation.Jacquet.JointIwahoriEigenCoefficient
import Langlands.BushnellKutzko.SplitTypeJacquet.LayerTransport

/-! # Spherical vectors in the upper-Borel Jacquet module -/

noncomputable section

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor Langlands.BaseChange
open Langlands.BushnellKutzko.SplitTypeJacquet

universe u v

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {m : ℕ}

/-- In a smooth complex representation, a nonzero spherical vector survives in the
upper-Borel Jacquet quotient and is fixed by the diagonal units. -/
theorem sphericalBorelJacquet_fixed_nonzero
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin (m + 1)) E) V) (hρ : IsSmooth ρ)
    (hsph : ∃ x : V, x ≠ 0 ∧ x ∈ fixedVectors ρ (principalLevelOpenSubgroup E m 0).toSubgroup) :
    let B := BlockShape.singletons (m + 1)
    let M := B.leviSubgroup E
    let K₀ := principalLevelOpenSubgroup E m 0
    ∃ y : fixedVectors (action ρ (B.unipotentSubgroup E) M
      (B.leviSubgroup_le_normalizer_unipotentSubgroup E)) (K₀.toSubgroup.comap M.subtype), y ≠ 0 := by
  dsimp only
  let B := BlockShape.singletons (m + 1)
  let K₀ := principalLevelOpenSubgroup E m 0
  let K₁ := principalLevelOpenSubgroup E m 1
  let hK₁ := isCompact_principalLevelOpenSubgroup E m 1
  let hπ := unif_irreducible (F := E)
  let I := rotationParahoric hπ B
  let hI := isCompact_rotationParahoric hπ B
  have hI₀ : I.toSubgroup ≤ K₀.toSubgroup := by
    change J0 E (blkOf B) ≤ principalLevelSubgroup E m 0
    rw [principalLevelSubgroup_zero]
    exact J0_le_Kint (blkOf B)
  have h₁I : K₁.toSubgroup ≤ I.toSubgroup :=
    (principalLevel_one_le_J1 (blkOf B)).trans J1_le_J0
  obtain ⟨x, hx, hxfix⟩ := hsph
  let xI : fixedVectors ρ I.toSubgroup := ⟨x, fixedVectors_antitone ρ hI₀ hxfix⟩
  let x₁ : fixedVectors ρ K₁.toSubgroup := ⟨x, fixedVectors_antitone ρ h₁I xI.property⟩
  let q := fixedJacquetMap ρ (B.unipotentSubgroup E) (B.leviSubgroup E)
    (B.leviSubgroup_le_normalizer_unipotentSubgroup E)
  refine ⟨q K₀.toSubgroup ⟨x, hxfix⟩, fun hy => hx ?_⟩
  have hy₀ : mk ρ (B.unipotentSubgroup E) x = 0 := congrArg Subtype.val hy
  have hy₁ : q K₁.toSubgroup x₁ = 0 := Subtype.ext hy₀
  obtain ⟨d, hd, hinj⟩ := exists_orderedDiagonal_compressedAction_pow_injective hπ ρ hρ
  let g := Iwasawa.diagonalUnits d
  have hg := principalLevelBorelContraction d hd (Nat.zero_lt_succ 0)
  obtain ⟨r, hr⟩ := fixedJacquetMap_kernel_locally_nilpotent ρ hρ hK₁ hg
    (B.leviSubgroup_le_normalizer_unipotentSubgroup E) x₁ hy₁
  rw [← IsWeakIwahoriContraction.compressedAction_pow ρ hρ hK₁ hg.factor
    hg.isWeakIwahoriContraction r] at hr
  let avgI := Compact.averageMap ρ hρ I hI
  let v := ρ (g ^ r) x
  have hr₁ : Compact.averageMap ρ hρ K₁ hK₁ v = 0 := congrArg Subtype.val hr
  have havg : avgI (Compact.averageMap ρ hρ K₁ hK₁ v) = avgI v :=
    map_averageMap_of_forall_eq ρ hρ K₁ hK₁ avgI v (avgI v)
      (fun k => averageMap_apply_of_mem ρ hρ I hI (h₁I k.property) v)
  have hxI : xI = 0 := by
    apply hinj r
    rw [map_zero]
    apply Subtype.ext
    change avgI v = 0
    rw [← havg, hr₁, map_zero]
  exact congrArg Subtype.val hxI

end Langlands.Jacquet
