import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements
import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationProof

/-! # Bijectivity of the integer-shift torus Moy–Prasad homomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

attribute [local irreducible] minimalCongruentModel IntegralModel.congruenceLieHom

set_option maxHeartbeats 1200000 in
/-- The torus Moy–Prasad homomorphism of KP Proposition B.10.16 is bijective. -/
theorem minimalCongruentMoyPrasadBijective : MinimalCongruentMoyPrasadBijectiveStatement.{u} := by
  intro F _ _ _ _ T _ hT h𝔩 hF r s hr hrs hs
  let : IsDiscreteValuationRing (fixedFieldIntegers F) := (fixedFieldIntegers_strictHenselian F).1
  let : HenselianLocalRing (fixedFieldIntegers F) := (fixedFieldIntegers_strictHenselian F).2.1
  let n := torusMoyPrasadLevel r hr
  have hn : n ≤ 2 * n := by
    rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  have hm : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
    rw [PNat.mul_coe, PNat.val_ofNat]
  let r₀ := torusMoyPrasadBase r
  let s₀ := s - ((n : ℕ) : ℝ≥0)
  have hnr : ((n : ℕ) : ℝ≥0) ≤ r := Nat.floor_le zero_le
  have hs₀ : s₀ + ((n : ℕ) : ℝ≥0) = s :=
    tsub_add_cancel_of_le (hnr.trans hrs)
  have hr₀s₀ : r₀ ≤ s₀ := by
    apply le_of_add_le_add_right (a := ((n : ℕ) : ℝ≥0))
    rw [torusMoyPrasadBase_add_level, hs₀]
    exact hrs
  let N := minimalCongruentModel F T hT r₀
  let M := minimalCongruentModel F T hT s₀
  obtain ⟨φ⟩ : Nonempty (M.val.Hom N.val (𝟙 T.toGrp)) := by
    apply exists_hom_of_map_integralPoints_le IntegralModel.smoothHomExtension F M.property.1 rfl
    rw [M.property.2.2, N.property.2.2]
    rintro _ ⟨x, hx, rfl⟩
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
      minimalCongruentPoints_antitone F T hT hr₀s₀ hx
  have hPr : N.val.congruenceSubgroupAt n = minimalCongruentPoints F T hT r :=
    congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr
  have hPs : M.val.congruenceSubgroupAt n = minimalCongruentPoints F T hT s := by
    rw [congruenceSubgroupAt_eq_minimalCongruentPoints F T hT s₀ n M.property.1 M.property.2.2,
      hs₀]
  have hP : N.val.congruenceSubgroupAt (2 * n) ≤ M.val.congruenceSubgroupAt n := by
    rw [hPs, congruenceSubgroupAt_eq_minimalCongruentPoints F T hT r₀ (2 * n) N.property.1
      N.property.2.2, torusMoyPrasadBase_add_two_mul_level]
    exact minimalCongruentPoints_antitone F T hT hs
  have hLr : N.val.lieLatticeAt n = minimalCongruentLie F T hT r :=
    lieLatticeAt_torusMoyPrasadLevel F T hT h𝔩 r hr
  have hLs : M.val.lieLatticeAt n = minimalCongruentLie F T hT s := by
    change (IsLocalRing.maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ)) • M.val.lieLattice = _
    rw [smul_lieLattice_eq_minimalCongruentLie F T hT h𝔩 s₀ (n : ℕ) M.property.1 M.property.2.2,
      hs₀]
  have hL : N.val.lieLatticeAt (2 * n) ≤ M.val.lieLatticeAt n := by
    rw [hLs]
    exact lieLatticeAt_two_mul_torusMoyPrasadLevel_le F T hT h𝔩 r s hr hs
  let ePoints := MulEquiv.subgroupCongr hPr.symm
  let eLattice := LinearEquiv.ofEq _ _ hLr
  let eLie : N.val.truncatedCongruenceLieQuotient M.val n ≃ₗ[fixedFieldIntegers F]
      minimalCongruentLieQuotient F T hT r s :=
    Submodule.Quotient.equiv _ _ eLattice (by
      ext X
      rw [Submodule.mem_map_equiv]
      change (X : GenericLie (fixedFieldIntegers F) T.toGrp) ∈ M.val.lieLatticeAt n ↔
        (X : GenericLie (fixedFieldIntegers F) T.toGrp) ∈ minimalCongruentLie F T hT s
      rw [hLs])
  let eLieMul := eLie.toAddEquiv.toMultiplicative
  let compare := IntegralModel.truncatedCongruenceLieHom N.property.1 hn hm hL
  have project (q : N.val.congruenceLieQuotient n (2 * n)) :
      minimalCongruentMoyPrasadLieMap F T hT h𝔩 r s hr hs q =
        eLie (Submodule.factor (Submodule.comap_mono hL) q) := by
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  have compare_mk (g : minimalCongruentPoints F T hT r) :
      minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs (QuotientGroup.mk g) =
        eLieMul (compare (ePoints g)) := by
    rw [minimalCongruentMoyPrasad_mk, minimalCongruentMoyPrasadHom_apply]
    exact congrArg Multiplicative.ofAdd (project _)
  have properties := IntegralModel.truncatedCongruenceLieProperties.{u}
  have hker : compare.ker = (M.val.congruenceSubgroupAt n).subgroupOf
      (N.val.congruenceSubgroupAt n) :=
    properties.2.1 _ _ T.toGrp M.val N.val φ M.property.1 N.property.1 n (2 * n) hn hm hL hP
  have hsurj : Function.Surjective compare :=
    properties.1 _ _ T.toGrp M.val N.val N.property.1 n (2 * n) hn hm hL
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [compare_mk, ← eLieMul.map_one] at hq
    have hg := MonoidHom.mem_ker.mpr (eLieMul.injective hq)
    rw [hker, Subgroup.mem_subgroupOf, hPs] at hg
    exact (QuotientGroup.eq_one_iff g).mpr hg
  · have composite_surjective : Function.Surjective (fun g => eLieMul (compare (ePoints g))) :=
      eLieMul.surjective.comp (hsurj.comp ePoints.surjective)
    intro q
    obtain ⟨g, hg⟩ := composite_surjective q
    exact ⟨QuotientGroup.mk g, (compare_mk g).trans hg⟩

end Langlands.Geometry.Building
