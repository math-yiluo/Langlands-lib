import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Classification.ParabolicConeSubgroupProof
import Langlands.Representation.Induction.OpenSubgroupRestriction

/-! # Restriction of covered parabolic induction to the determinant-power subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open Geometric (blockIndex)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

local notation "P" => kpParabolicTriple σ D hn B
local notation "N" => determinantPowerPreimageOpenSubgroup n σ hn D

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant map is surjective on the covered Levi of a positive-rank block shape. -/
theorem exists_leviPreimage_determinant (hr : 0 < r) (a : Fˣ) :
    ∃ m ∈ leviPreimage B σ, determinant (projection σ m) = a := by
  classical
  let j : Fin r := ⟨0, hr⟩
  let t : Fin r → Fˣ := Pi.mulSingle j a
  obtain ⟨m, hm⟩ := projection_surjective σ (diagonalUnits t)
  refine ⟨m, ?_, ?_⟩
  · change projection σ m ∈ B.leviSubgroup F
    rw [hm, mem_leviSubgroup_iff_blockIndex]
    intro i k hik
    have hik' : i ≠ k := fun he => hik (congrArg (blockIndex B) he)
    change (diagonalUnits t).val i k = 0
    rw [diagonalUnits_val, Matrix.diagonal_apply_ne _ hik']
  · rw [hm, determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']

/-- The determinant-power subgroup meets every left coset of the covered parabolic. The
left factor can be chosen in the covered Levi. -/
theorem kpParabolic_factor_determinantPower (hr : 0 < r) :
    letI := D.topology
    ∀ x : σ.Extension, ∃ p : (P).P, ∃ y : N, x = (p : σ.Extension) * (y : σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro x
  obtain ⟨m, hm, hdet⟩ := exists_leviPreimage_determinant σ B hr (determinant (projection σ x))
  have hy : m⁻¹ * x ∈ N := by
    let det : GeneralLinear r F →* Fˣ := determinant
    change det (projection σ (m⁻¹ * x)) ∈ (powMonoidHom (α := Fˣ) n).range
    rw [map_mul (projection σ), map_inv (projection σ), map_mul det, map_inv det,
      show det (projection σ m) = determinant (projection σ x) from hdet, inv_mul_cancel]
    exact Subgroup.one_mem _
  refine ⟨⟨m, (P).M_le_P hm⟩, ⟨m⁻¹ * x, hy⟩, ?_⟩
  exact (mul_inv_cancel_left m x).symm

/-- Restricting normalized induction to the determinant-power subgroup gives smooth induction
from its intersection with the covered parabolic, with the original normalized covariance
restricted to that intersection. -/
def kpNormalizedInductionDetPowerEquiv (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let α := (trivialRadicalCharacter P).inducingRepresentation A.obj.representation
    Representation.Equiv
      (((kpNormalizedInduction σ D hn ε B).obj A).obj.representation.comp (N).toSubgroup.subtype)
      (Induction.smoothInduced ((P).P.comap (N).toSubgroup.subtype)
        (Induction.openSubgroupInducingRepresentation (P).P N α)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact Induction.openSubgroupInductionEquiv (P).P N
    ((trivialRadicalCharacter P).inducingRepresentation A.obj.representation)
    (kpParabolic_factor_determinantPower σ D hn B hr)

end Langlands.KazhdanPatterson
