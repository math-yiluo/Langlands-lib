import Langlands.Covering.BrylinskiDeligne.PGL2IntegralSplittingStatement
import Langlands.KTheory.HilbertNormResidueTameProof
import Langlands.GaloisCohomology.Local.Arithmetic.Units
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-!
# Proof that the double cover of `PGL₂` splits over `PGL₂(𝒪)` exactly for even order

By the tame formula, `(η, b)₂` for an integral unit `b` is the residue power of the reduction
of `b`, raised to the normalized order of `η`. For even order the character is trivial on
`𝒪ˣ`, so `g ↦ [(g, 1)]` descends to a section over `PGL₂(𝒪)`. For odd order, a unit `b`
whose reduction generates the residue units has `(η, b)₂ ≠ 1`; the class of the matrix with
rows `(0, b)` and `(1, 0)` is an involution of `PGL₂(𝒪)`, while every lift of its image
squares to the inclusion of `(η, b)₂⁻¹ ≠ 1`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KTheory Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local
  ValuativeRel IsLocalRing

universe u

/-- Every element of `μ₂(F)` squares to one. -/
private theorem rootsOfUnity_two_sq {F : Type u} [Field F] (z : rootsOfUnity 2 F) : z ^ 2 = 1 :=
  Subtype.ext ((mem_rootsOfUnity 2 _).mp z.2)

/-- An element of `μ₂(F)` raised to an even power is one. -/
private theorem zpow_even {F : Type u} [Field F] {z : rootsOfUnity 2 F} {k : ℤ} (hk : Even k) :
    z ^ k = 1 := by
  obtain ⟨r, rfl⟩ := hk
  rw [← two_mul, zpow_mul, zpow_two, ← sq, rootsOfUnity_two_sq, one_zpow]

/-- An element of `μ₂(F)` raised to an odd power is itself. -/
private theorem zpow_odd {F : Type u} [Field F] {z : rootsOfUnity 2 F} {k : ℤ} (hk : Odd k) :
    z ^ k = z := by
  obtain ⟨r, rfl⟩ := hk
  rw [zpow_add_one, zpow_mul, zpow_two, ← sq, rootsOfUnity_two_sq, one_zpow, one_mul]

section IntegralUnits

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The quadratic Hilbert symbol of `η` and an integral unit `b` is the residue power of the
reduction of `b`, raised to the normalized order of `η` (tame formula). -/
private theorem hilbertNormResidue_integerUnit (h2 : (2 : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots 2 F).Nonempty) (η : Fˣ) (b : 𝒪[F]ˣ) :
    hilbertNormResidue hζ η (integerUnitsMap F b) =
      tameResiduePower h2 hζ (unitsToResidue F b) ^ normalizedUnitOrder F (.ofMul η) := by
  let v := discreteLocalValuation F
  let ofUnit : v.valuationSubring.unitGroup :=
    ⟨integerUnitsMap F b, (Valuation.mem_unitGroup_iff F v _).mpr (by
      change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (valuation F (integerUnitsMap F b : Fˣ)) = 1
      rw [valuation_integerUnitsMap, map_one])⟩
  have hred : Units.map (discreteResidueEquiv F).toMonoidHom
      (v.valuationSubring.unitGroupToResidueFieldUnits ofUnit) = unitsToResidue F b :=
    Units.ext rfl
  rw [hilbertNormResidue_tame h2 hζ η (integerUnitsMap F b),
    show integerUnitsMap F b = (ofUnit : Fˣ) from rfl, tameSymbol_swap v (ofUnit : Fˣ) η,
    tameSymbol_unitGroup_left v ofUnit η, map_inv, map_inv, map_inv, inv_inv, map_zpow, hred,
    map_zpow]
  rfl

/-- A lift of a generator of the residue units has nontrivial quadratic residue power. -/
private theorem exists_tameResiduePower_ne_one (h2 : (2 : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots 2 F).Nonempty) :
    ∃ b : 𝒪[F]ˣ, tameResiduePower h2 hζ (unitsToResidue F b) ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := 𝓀[F]ˣ)
  obtain ⟨x, hx⟩ := residue_surjective (R := 𝒪[F]) (g : 𝓀[F])
  have hxu : IsUnit x := (residue_ne_zero_iff_isUnit x).mp (hx ▸ g.ne_zero)
  refine ⟨hxu.unit, fun h => ?_⟩
  have hb : unitsToResidue F hxu.unit = g := Units.ext (by
    rw [coe_unitsToResidue, IsUnit.unit_spec, hx])
  rw [hb] at h
  have hpow := rootsOfUnityReduction_tameResiduePower h2 hζ g
  rw [h, map_one, ← Nat.card_units] at hpow
  have hN : 0 < Nat.card 𝓀[F]ˣ := Nat.card_pos
  have hd : 2 ∣ Nat.card 𝓀[F]ˣ := by
    rw [Nat.card_units]
    exact rootDegree_dvd_residueCard_sub_one h2 hζ
  refine pow_ne_one_of_lt_orderOf (x := g) (n := Nat.card 𝓀[F]ˣ / 2) ?_ ?_ hpow.symm
  · obtain ⟨m, hm⟩ := hd
    omega
  · rw [hg]
    omega

end IntegralUnits

/-- The double cover of `PGL₂(F)` attached to `η` splits over `PGL₂(𝒪)` exactly when the
normalized order of `η` is even (residue characteristic odd). -/
theorem pgl2IntegralSplitting : PGL2IntegralSplittingStatement.{u} := by
  intro F _ _ _ _ h2 hζ η
  set c := hilbertNormResiduePairing hζ η
  have hcu (b : 𝒪[F]ˣ) : c (Units.map (algebraMap 𝒪[F] F).toMonoidHom b) =
      tameResiduePower h2 hζ (unitsToResidue F b) ^ normalizedUnitOrder F (.ofMul η) :=
    hilbertNormResidue_integerUnit h2 hζ η b
  constructor
  · rintro ⟨s, hs⟩
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨b, hb⟩ := exists_tameResiduePower_ne_one h2 hζ
    let bF := Units.map (algebraMap 𝒪[F] F).toMonoidHom b
    let x : Matrix.ProjGenLinGroup (Fin 2) 𝒪[F] :=
      Matrix.ProjGenLinGroup.mk (PGL2ScalarGraph.swapMatrix b)
    have hx : x ^ 2 = 1 := by
      rw [← map_pow, PGL2ScalarGraph.swapMatrix_sq, Matrix.ProjGenLinGroup.mk_scalar]
    have hproj : PGL2ScalarGraph.projection c (s x) =
        PGL2ScalarGraph.projection c (PGL2ScalarGraph.swapLift c bF) := by
      rw [← MonoidHom.comp_apply, hs, PGL2ScalarGraph.projection_swapLift,
        Matrix.ProjGenLinGroup.map_mk, PGL2ScalarGraph.map_swapMatrix]
    have hmem : (PGL2ScalarGraph.swapLift c bF)⁻¹ * s x ∈
        (PGL2ScalarGraph.projection c).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hproj, inv_mul_cancel]
    rw [PGL2ScalarGraph.ker_projection] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hsx : s x = PGL2ScalarGraph.swapLift c bF * PGL2ScalarGraph.inclusion c a := by
      rw [ha, mul_inv_cancel_left]
    have hcomm : Commute (PGL2ScalarGraph.swapLift c bF) (PGL2ScalarGraph.inclusion c a) :=
      Subgroup.mem_center_iff.mp (PGL2ScalarGraph.inclusion_le_center c ⟨a, rfl⟩) _
    have hsq : s x ^ 2 = 1 := by rw [← map_pow, hx, map_one]
    rw [hsx, hcomm.mul_pow, PGL2ScalarGraph.swapLift_sq, ← map_pow, rootsOfUnity_two_sq, map_one,
      mul_one, ← map_one (PGL2ScalarGraph.inclusion c)] at hsq
    have h1 : c bF = 1 := inv_eq_one.mp (PGL2ScalarGraph.inclusion_injective c hsq)
    rw [hcu, zpow_odd hodd] at h1
    exact hb h1
  · intro heven
    have htrivial (z : 𝒪[F]ˣ) : c (Units.map (algebraMap 𝒪[F] F).toMonoidHom z) = 1 :=
      (hcu z).trans (zpow_even heven)
    let f : GL (Fin 2) 𝒪[F] →* PGL2ScalarGraph.Extension c :=
      (PGL2ScalarGraph.mk c).comp ((MonoidHom.inl _ _).comp
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)))
    have hker : Subgroup.center (GL (Fin 2) 𝒪[F]) ≤ f.ker := by
      intro g hg
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
      obtain ⟨z, rfl⟩ := hg
      rw [MonoidHom.mem_ker]
      change PGL2ScalarGraph.mk c (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z), 1) = 1
      rw [Matrix.GeneralLinearGroup.map_scalar, PGL2ScalarGraph.mk_scalar_one]
      change PGL2ScalarGraph.inclusion c (c (Units.map (algebraMap 𝒪[F] F).toMonoidHom z))⁻¹ = 1
      rw [htrivial z, inv_one, map_one]
    refine ⟨QuotientGroup.lift _ f hker, MonoidHom.ext fun g => ?_⟩
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk g => rfl

end Langlands.Covering.BrylinskiDeligne
