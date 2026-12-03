import Langlands.Geometry.Building.KPLieGradedResidue

/-! # Shifting the Moy–Prasad Lie grade to a nonnegative depth -/

noncomputable section

universe u

open AlgebraicGeometry
open scoped NNReal Pointwise ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} (L : P.LieFiltrationData)

set_option quotPrecheck false in
local notation "R₀" => ↥𝒪[F]
local notation "V" => GenericLie R₀ G

private theorem mem_real_iff_generator_smul {x : P.Apartment} {r : ℝ} {a : R₀}
    (ha : Ideal.span {a} = 𝓂[F] ^ indexShift r) {X : V} :
    X ∈ L.lieFiltrationReal x r ↔
      a • X ∈ L.lieFiltrationReal x (shiftedIndex r : ℝ) := by
  rw [mem_lieFiltrationReal, lieFiltrationReal_coe, ← ha]
  refine ⟨fun h => h _ (Ideal.mem_span_singleton_self _), fun h b hb => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [mul_smul]
  exact Submodule.smul_mem _ c h

private theorem shiftRightWindow (r : ℝ) :
    ∃ b : ℝ, r < b ∧ ∀ s : ℝ, r ≤ s → s < b → indexShift s = indexShift r := by
  by_cases hn : indexShift r = 0
  · refine ⟨r + 1, lt_add_one r, fun s hrs _ => ?_⟩
    exact Nat.le_antisymm (Nat.ceil_mono (neg_le_neg hrs)) (by rw [hn]; exact Nat.zero_le _)
  · have h := (Nat.ceil_eq_iff hn).1 (show ⌈-r⌉₊ = indexShift r from rfl)
    refine ⟨-((indexShift r - 1 : ℕ) : ℝ), by linarith [h.1], fun s hrs hs => ?_⟩
    exact (Nat.ceil_eq_iff hn).2 ⟨by linarith, (neg_le_neg hrs).trans h.2⟩

private theorem mem_plusReal_iff_generator_smul (hL : L.IsPeriodic) {x : P.Apartment}
    {r : ℝ} {a : R₀} (ha : Ideal.span {a} = 𝓂[F] ^ indexShift r) {X : V} :
    X ∈ L.lieFiltrationPlusReal x r ↔
      a • X ∈ L.lieFiltrationPlusReal x (shiftedIndex r : ℝ) := by
  obtain ⟨b, hrb, hb⟩ := shiftRightWindow r
  have hindex (s : ℝ) (hrs : r < s) (hsb : s < b) :
      (shiftedIndex s : ℝ) = s + indexShift r := by
    change s + (indexShift s : ℝ) = _
    rw [hb s hrs.le hsb]
  rw [L.mem_lieFiltrationPlusReal hL, L.mem_lieFiltrationPlusReal hL]
  constructor
  · rintro ⟨t, hrt, hX⟩
    obtain ⟨s, hrs, hs⟩ := exists_between (lt_min hrt hrb)
    have hsb := hs.trans_le (min_le_right t b)
    have hmem := L.lieFiltrationReal_antitone hL x (hs.le.trans (min_le_left t b)) hX
    refine ⟨shiftedIndex s, ?_, (L.mem_real_iff_generator_smul
      (ha.trans (congrArg (fun n => 𝓂[F] ^ n) (hb s hrs.le hsb).symm))).1 hmem⟩
    rw [hindex s hrs hsb]
    change r + (indexShift r : ℝ) < _
    linarith
  · rintro ⟨t, ht, hX⟩
    change r + (indexShift r : ℝ) < t at ht
    obtain ⟨s, hrs, hs⟩ := exists_between (lt_min hrb (show r < t - indexShift r by linarith))
    have hsb := hs.trans_le (min_le_left b (t - indexShift r))
    have hst : (shiftedIndex s : ℝ) ≤ t := by
      rw [hindex s hrs hsb]
      have := hs.trans_le (min_le_right b (t - indexShift r))
      linarith
    refine ⟨s, hrs, (L.mem_real_iff_generator_smul
      (ha.trans (congrArg (fun n => 𝓂[F] ^ n) (hb s hrs.le hsb).symm))).2 ?_⟩
    exact L.lieFiltrationReal_antitone hL x hst hX

private theorem span_uniformizer_pow {π : R₀} (hπ : Irreducible π) (n : ℕ) :
    Ideal.span {π ^ n} = 𝓂[F] ^ n := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.span_singleton_pow]

variable {L}

/-- Every real-depth lattice is a lattice if the nonnegative-depth lattice at the shifted
index is one. Multiplication by the inverse of a uniformizer power gives the real-depth
lattice as a unit multiple in the generic Lie space. -/
theorem lieFiltrationReal_isLattice_of_shiftedIndex (x : P.Apartment) (r : ℝ)
    [Submodule.IsLattice F (L.lieFiltration x (shiftedIndex r))] :
    Submodule.IsLattice F (L.lieFiltrationReal x r) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  let a := π ^ indexShift r
  have ha₀ : (a : F) ≠ 0 := fun h => (pow_ne_zero _ hπ.ne_zero) (Subtype.ext h)
  let u := Units.mk0 (a : F) ha₀
  have hu (X : V) : u • X = a • X := rfl
  have heq : L.lieFiltrationReal x r = u⁻¹ • L.lieFiltration x (shiftedIndex r) := by
    ext X
    rw [L.mem_real_iff_generator_smul (span_uniformizer_pow hπ (indexShift r)),
      lieFiltrationReal_coe, ← hu]
    have hmem := Submodule.mem_smul_pointwise_iff_exists X u⁻¹ (L.lieFiltration x (shiftedIndex r))
    refine ⟨fun hX => hmem.2 ⟨u • X, hX, inv_smul_smul _ _⟩, fun hX => ?_⟩
    obtain ⟨Y, hY, rfl⟩ := hmem.1 hX
    simpa only [smul_inv_smul] using hY
  rw [heq]
  exact Submodule.IsLattice.smul F _ u⁻¹

variable (L)

/-- Multiplication by a uniformizer power identifies the residue Lie grade at `r` with the
one at `shiftedIndex r` and intertwines the adjoint actions of the filtration stabilizer. -/
theorem exists_gradedLieShiftEquiv (hL : L.IsPeriodic) (x : P.Apartment) (r : ℝ) :
    let t := (shiftedIndex r : ℝ)
    letI := L.gradedLieResidueModule hL x r
    letI := L.gradedLieResidueModule hL x t
    ∃ e : L.gradedLie x r ≃ₗ[𝓀[F]] L.gradedLie x t,
      ∀ (g : L.filtrationStabilizer x) (Y : L.gradedLie x r),
        e (L.gradedAdjoint x r g Y) = L.gradedAdjoint x t g (e Y) := by
  let t := (shiftedIndex r : ℝ)
  let := L.gradedLieResidueModule hL x r
  let := L.gradedLieResidueModule hL x t
  have := L.gradedLieResidue_isScalarTower hL x r
  have := L.gradedLieResidue_isScalarTower hL x t
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  let a := π ^ indexShift r
  have ha : Ideal.span {a} = 𝓂[F] ^ indexShift r := span_uniformizer_pow hπ _
  have ha₀ : (a : F) ≠ 0 := fun h => (pow_ne_zero _ hπ.ne_zero) (Subtype.ext h)
  let m : V ≃ₗ[R₀] V := (LinearEquiv.smulOfNeZero F V (a : F) ha₀).restrictScalars R₀
  have hm (X : V) : m X = a • X := rfl
  let A := L.lieFiltrationReal x r
  let B := L.lieFiltrationReal x t
  have hmap : A.map m.toLinearMap = B := by
    ext X
    obtain ⟨Y, rfl⟩ := m.surjective X
    rw [Submodule.mem_map]
    exact ⟨fun ⟨Z, hZ, he⟩ => (L.mem_real_iff_generator_smul ha).1
      (show Y ∈ A from m.injective he ▸ hZ),
      fun hY => ⟨Y, (L.mem_real_iff_generator_smul ha).2 (by simpa only [hm] using hY), rfl⟩⟩
  let f := m.ofSubmodules A B hmap
  have hf (X : A) : (f X : V) = a • (X : V) := hm X
  let A' := (L.lieFiltrationPlusReal x r).comap A.subtype
  let B' := (L.lieFiltrationPlusReal x t).comap B.subtype
  have hmap' : A'.map f.toLinearMap = B' := by
    ext X
    obtain ⟨Y, rfl⟩ := f.surjective X
    rw [Submodule.mem_map]
    have heq : Y ∈ A' ↔ f Y ∈ B' := by
      change (Y : V) ∈ L.lieFiltrationPlusReal x r ↔ (f Y : V) ∈ L.lieFiltrationPlusReal x t
      rw [hf]
      exact L.mem_plusReal_iff_generator_smul hL ha
    exact ⟨fun ⟨Z, hZ, he⟩ => heq.1 (f.injective he ▸ hZ), fun hY => ⟨Y, heq.2 hY, rfl⟩⟩
  let e := Submodule.Quotient.equiv A' B' f hmap'
  have hs : Function.Surjective (algebraMap R₀ 𝓀[F]) := IsLocalRing.residue_surjective
  refine ⟨e.extendScalarsOfSurjective hs, fun g Y => ?_⟩
  obtain ⟨Y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ Y
  change e (L.gradedAdjointMap x r g (Submodule.Quotient.mk Y₀)) =
    L.gradedAdjointMap x t g (Submodule.Quotient.mk (f Y₀))
  rw [L.gradedAdjointMap_mk, L.gradedAdjointMap_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change (f _ : V) = GenericLie.adjoint R₀ (g : rationalPoints G) (f Y₀ : V)
  rw [hf, hf, map_smul]

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
