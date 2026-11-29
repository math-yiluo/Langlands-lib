import Langlands.Geometry.Building.GeneralLinearLengthZeroStatement
import Langlands.Geometry.Building.DepthZero.GeneralLinear.LengthZeroTransport
import Langlands.Geometry.Building.DepthZero.GeneralLinear.DeterminantOrder
import Langlands.Geometry.Building.DepthZero.GeneralLinear.Central
import Langlands.Geometry.Building.ChamberFixerLemmas
import Langlands.Geometry.Building.IwahoriWeylProof
import Langlands.BruhatTits.MaximalProP.AvailableChamberSplit
import Langlands.BruhatTits.IntegralModels.ApartmentFacetBounds

/-!
# The length-zero part of the Iwahori–Weyl group of `GL_N`

This module proves `GeneralLinearLengthZeroStatement` (`generalLinearLengthZero`). For building
data `D` of `GL_N`, `N ≥ 1`, over a nonarchimedean local field, it shows: `G(F)/G(F)^0 ≅ ℤ`
through `ord ∘ det`; for every chamber `C` the stabilizer `Ω_C` of `C` in the Iwahori–Weyl
group is infinite cyclic and maps bijectively onto `G(F)/G(F)^0`; a generator cycles the `N`
vertices of `C`; and the pointwise fixer of `C` is `F^× · P_C`, strictly smaller than the
setwise stabilizer when `N ≥ 2`. The main input is a rotation of `C`
(`exists_isChamberRotation_of_isChamber`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.GeneralLinearParahoric

/-- If `f : ℤ → X` has `f a = f b ↔ N ∣ a - b` and `d = ±1`, then `k ↦ f (d k)` is injective
on `{0, …, N - 1}`, takes every value of `f` there, and `f (d N) = f 0`. -/
theorem cycle_of_eq_iff_dvd {X : Type*} {N : ℕ} (hN : 0 < N) (f : ℤ → X)
    (hf : ∀ a b, f a = f b ↔ (N : ℤ) ∣ a - b) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    Function.Injective (fun k : Fin N => f (d * ((k : ℕ) : ℤ))) ∧
      Set.range (fun k : Fin N => f (d * ((k : ℕ) : ℤ))) = Set.range f ∧
      f (d * (N : ℤ)) = f 0 := by
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun k l hkl => ?_, ?_, ?_⟩
  · have h1 := (hf _ _).1 hkl
    have h2 : (N : ℤ) ∣ ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) := by
      have h3 := dvd_mul_of_dvd_right h1 d
      rwa [mul_sub, ← mul_assoc, ← mul_assoc, hdd, one_mul, one_mul] at h3
    have h4 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt]
      constructor <;> omega)
    exact Fin.ext (by omega)
  · apply Set.Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨a, rfl⟩
      have h0 := Int.emod_nonneg (d * a) hpos.ne'
      have hlt := Int.emod_lt_of_pos (d * a) hpos
      refine ⟨⟨((d * a) % (N : ℤ)).toNat, by omega⟩, ?_⟩
      show f (d * (((d * a) % (N : ℤ)).toNat : ℤ)) = f a
      rw [Int.toNat_of_nonneg h0, hf]
      have h2 := (Int.mod_modEq (d * a) N).mul_left d
      rw [← mul_assoc, hdd, one_mul] at h2
      exact h2.symm.dvd
  · rw [hf, sub_zero]
    exact dvd_mul_left _ _

/-- A central rational point of `GL_N` is a scalar matrix. -/
theorem exists_eq_scalarPoint_of_mem_center {F : Type u} [Field F] {N : ℕ}
    {g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
    (hg : g ∈ Subgroup.center _) : ∃ u : Fˣ, g = scalarPoint u := by
  have h1 : toMatrixGL g ∈ Subgroup.center (GL (Fin N) F) := by
    rw [Subgroup.mem_center_iff] at hg ⊢
    intro M
    have h2 := congrArg toMatrixGL (hg (toMatrixGL.symm M))
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at h2
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨u, toMatrixGL.injective ?_⟩
  rw [scalarPoint, MulEquiv.apply_symm_apply, ← hu]
  ext : 1
  rw [Matrix.GeneralLinearGroup.coe_scalar, coe_diagGL, Matrix.scalar_apply]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- A normalizer point maps the image of a subset of the apartment to the image of its
translate. -/
theorem normalizer_smul_image_apartmentMap
    (B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (n : normalizerPoints B.i) (S : Set B.Apartment) :
    (n : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) •
        (B.apartmentMap '' S) = B.apartmentMap '' (n • S) := by
  rw [← Set.image_smul, Set.image_image, ← Set.image_smul, Set.image_image]
  exact Set.image_congr fun x _ => B.normalizer_smul_apartmentMap n x

/-- The determinant order of a scalar matrix `u · 1` is `N · ord(u)`. -/
theorem detOrder_scalarPoint (u : Fˣ) :
    detOrder F N (scalarPoint u) = Plancherel.fieldOrderUnits F u ^ N := by
  rw [detOrder_apply, scalarPoint, MulEquiv.apply_symm_apply, ← map_pow]
  congr 1
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_diagGL, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Units.val_pow_eq_pow_val]

end Langlands.Geometry.Building.GeneralLinearParahoric

namespace Langlands.Geometry.Building

open GeneralLinearParahoric

/-- **The length-zero part of the Iwahori–Weyl group of `GL_N` is infinite cyclic.** -/
theorem generalLinearLengthZero : GeneralLinearLengthZeroStatement.{u} := by
  intro F _ _ _ _ N D hD hN1
  dsimp only
  have hN0 : 0 < N := hN1
  have hA : D.base.apartment.SatisfiesApartmentAxioms D.base.centralizer :=
    hD.affineRootSystem.apartmentAxioms
  obtain ⟨hNn, hGn, -, -, -⟩ := iwahoriWeylExactSequence F _ D.base hA
  refine ⟨hNn, hGn, ⟨zeroSubgroupQuotientEquiv D hD hN1, fun g => rfl⟩, ?_⟩
  intro C hC
  obtain ⟨_, _, _, _, hbij⟩ := iwahoriWeylChamberSplitting F _ D.base hA C hC
  obtain ⟨τ, x₀, y, hR⟩ := exists_isChamberRotation_of_isChamber D.base hA hN0 hC
  have hτC : τ ∈ D.base.normalizerStabilizer C := hR.smul_eq
  have he : ∀ n : normalizerPoints D.base.i,
      zeroSubgroupQuotientEquiv D hD hN1 (D.base.toComponents (QuotientGroup.mk n)) =
        detOrder F N (n : rationalPoints _) := fun n => rfl
  have hτdet : detOrder F N (τ : rationalPoints _) = Multiplicative.ofAdd 1 := hR.det_eq
  have hker : ∀ g, g ∈ D.base.zeroSubgroup ↔ detOrder F N g = 1 := fun g => by
    rw [← MonoidHom.mem_ker, ker_detOrder D hD]
  have hx₀ : AffineRootSystem.IsFaceOf D.base.affineRoots {x₀} C := by
    have hmem : x₀ ∈ {x | AffineRootSystem.IsFaceOf D.base.affineRoots {x} C} := by
      rw [hR.setOf_isFaceOf]
      refine ⟨0, ?_⟩
      show τ ^ (0 : ℤ) • x₀ = x₀
      rw [zpow_zero, one_smul]
    exact hmem
  refine ⟨⟨(MulEquiv.ofBijective _ hbij).trans (zeroSubgroupQuotientEquiv D hD hN1)⟩, hbij,
    ?_, ?_, ?_⟩
  · -- the generator of `Ω_C` cycles the vertices of `C`
    intro hN2 n hn hgen
    have hmem : (QuotientGroup.mk τ : D.base.IwahoriWeylGroup) ∈
        Subgroup.zpowers (QuotientGroup.mk n : D.base.IwahoriWeylGroup) := by
      rw [hgen]
      exact ⟨τ, hτC, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    rw [← QuotientGroup.mk_zpow] at hk
    have hk' := congrArg
      (fun w => zeroSubgroupQuotientEquiv D hD hN1 (D.base.toComponents w)) hk
    simp only [he, Subgroup.coe_zpow, map_zpow, hτdet] at hk'
    set d := Multiplicative.toAdd (detOrder F N (n : rationalPoints _)) with hd
    have hkd : k * d = 1 := by
      have h1 := congrArg Multiplicative.toAdd hk'
      rwa [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h1
    have hd1 : d = 1 ∨ d = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hkd)
    have hmC : (τ ^ d)⁻¹ * n ∈ D.base.normalizerStabilizer C :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hτC d)) hn
    have hm0 : D.base.toComponents (QuotientGroup.mk ((τ ^ d)⁻¹ * n)) = 1 := by
      rw [ParahoricBuildingData.toComponents_mk, QuotientGroup.eq_one_iff, hker,
        Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, map_mul, map_inv, map_zpow, hτdet]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, ← hd, toAdd_one, smul_eq_mul, mul_one,
        neg_add_cancel]
    have h1 := @hbij.1 ⟨QuotientGroup.mk ((τ ^ d)⁻¹ * n), ⟨_, hmC, rfl⟩⟩ 1 (by
      rw [map_one]
      exact hm0)
    have hmZ : (τ ^ d)⁻¹ * n ∈ D.base.normalizerZero :=
      (QuotientGroup.eq_one_iff _).1 (Subtype.ext_iff.1 h1)
    have hact : ∀ x : D.base.Apartment, n • x = τ ^ d • x := fun x =>
      (D.base.smul_eq_smul_of_mk_eq (QuotientGroup.eq.2 hmZ) x).symm
    have hpow : ∀ (j : ℕ) (x : D.base.Apartment), n ^ j • x = τ ^ (d * (j : ℤ)) • x := by
      intro j
      induction j with
      | zero =>
        intro x
        rw [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, one_smul]
      | succ j ih =>
        intro x
        rw [pow_succ', mul_smul, ih, hact, smul_smul, ← _root_.zpow_add,
          show d * ((j + 1 : ℕ) : ℤ) = d + d * j by push_cast; ring]
    obtain ⟨hinj, hrange, hper⟩ :=
      cycle_of_eq_iff_dvd hN0 (fun a : ℤ => τ ^ a • x₀) hR.zpow_smul_eq_iff hd1
    have hfun : (fun k : Fin N => (n ^ (k : ℕ)) • x₀) =
        fun k : Fin N => τ ^ (d * ((k : ℕ) : ℤ)) • x₀ :=
      funext fun k => hpow k x₀
    refine ⟨x₀, ?_, ?_, ?_⟩
    · rw [hfun]
      exact hinj
    · rw [hfun, hrange]
      exact hR.setOf_isFaceOf.symm
    · rw [hpow]
      exact hper.trans (by show τ ^ (0 : ℤ) • x₀ = x₀; rw [zpow_zero, one_smul])
  · -- the pointwise fixer of the chamber is `F^× · P_C`
    apply le_antisymm
    · intro g hg
      set d := Multiplicative.toAdd (detOrder F N g) with hd
      have hgY : g • (D.base.apartmentMap '' C) = D.base.apartmentMap '' C := by
        ext z
        rw [Set.mem_smul_set]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [D.base.apartment.mem_pointwiseFixer.1 hg w hw]
          exact hw
        · intro hz
          exact ⟨z, hz, D.base.apartment.mem_pointwiseFixer.1 hg z hz⟩
      have htY : ((τ ^ (-d) : normalizerPoints D.base.i) : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) •
          (D.base.apartmentMap '' C) = D.base.apartmentMap '' C := by
        rw [normalizer_smul_image_apartmentMap,
          D.base.mem_normalizerStabilizer.1 (Subgroup.zpow_mem _ hτC (-d))]
      have hh0 : ((τ ^ (-d) : normalizerPoints D.base.i) : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) * g ∈
          D.base.zeroSubgroup := by
        rw [hker, map_mul, Subgroup.coe_zpow, map_zpow, hτdet]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_zpow, toAdd_ofAdd, ← hd, toAdd_one, smul_eq_mul, mul_one,
          neg_add_cancel]
      have hhst : ((τ ^ (-d) : normalizerPoints D.base.i) : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) * g ∈
          D.base.zeroStabilizer (D.base.apartmentMap '' C) :=
        ⟨hh0, MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, hgY, htY])⟩
      rw [BruhatTits.MaximalProP.zeroStabilizer_eq_chamberFacetZeroFixer hD hC] at hhst
      have hhfix : ((τ ^ (-d) : normalizerPoints D.base.i) : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) * g ∈
          D.base.pointwiseFixer (D.base.apartmentMap '' C) := (Subgroup.mem_inf.1 hhst).1
      have htfix : ((τ ^ (-d) : normalizerPoints D.base.i) : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) ∈
          D.base.pointwiseFixer (D.base.apartmentMap '' C) := by
        have h1 := Subgroup.mul_mem _ hhfix (Subgroup.inv_mem _ hg)
        rwa [mul_inv_cancel_right] at h1
      have htx : τ ^ (-d) • x₀ = x₀ :=
        D.base.smul_eq_self_of_isFaceOf
          ((D.base.normalizer_mem_pointwiseFixer_iff _ C).1 htfix) hx₀
      have hNd : (N : ℤ) ∣ d := by
        have h1 := (hR.zpow_smul_eq_iff (-d) 0).1 (by rw [zpow_zero, one_smul]; exact htx)
        rwa [sub_zero, Int.dvd_neg] at h1
      obtain ⟨q, hq⟩ := hNd
      set u : Fˣ := (Matrix.GeneralLinearGroup.det
        (toMatrixGL (τ : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))))) ^
          q with hu
      have hsdet : detOrder F N (scalarPoint u) = Multiplicative.ofAdd d := by
        rw [detOrder_scalarPoint, hu, map_zpow, hR.det_eq]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, hq, smul_eq_mul, mul_one,
          nsmul_eq_mul]
      have hs_center : scalarPoint u ∈ Subgroup.center
          (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
        Subgroup.mem_center_iff.2 fun h => (scalarPoint_commute u h).symm
      have hg' : (scalarPoint u)⁻¹ * g ∈ D.base.parahoric C := by
        apply hD.rootGroupAction.zeroFixer_le_parahoric hC.isFacet.nonempty
          (BruhatTits.IntegralModels.isBoundedSubset_of_isFacet_of_satisfiesApartmentAxioms
            D.base.toValuationBuildingData hA hC.isFacet)
        rw [D.base.mem_zeroFixer]
        refine ⟨?_, fun x hx => ?_⟩
        · rw [hker, map_mul, map_inv, hsdet]
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, ← hd, toAdd_one, neg_add_cancel]
        · rw [mul_smul, D.base.apartment.mem_pointwiseFixer.1 hg _ ⟨x, hx, rfl⟩]
          exact (ValuationBuildingData.mem_fixer _).1 (Subgroup.inv_mem _
            (scalarPoint_mem_fixer D.base.toValuationBuildingData u (D.base.apartmentMap x)))
      rw [← mul_inv_cancel_left (scalarPoint u) g]
      exact Subgroup.mul_mem_sup hs_center hg'
    · apply sup_le
      · intro z hz
        rw [D.base.apartment.mem_pointwiseFixer]
        rintro _ ⟨x, -, rfl⟩
        obtain ⟨u, rfl⟩ := exists_eq_scalarPoint_of_mem_center hz
        exact (ValuationBuildingData.mem_fixer _).1
          (scalarPoint_mem_fixer D.base.toValuationBuildingData u (D.base.apartmentMap x))
      · exact D.base.parahoric_le_pointwiseFixer C
  · -- the pointwise fixer is strictly smaller than the setwise stabilizer
    intro hN2
    rw [IsConcreteLE.lt_iff_le_and_exists]
    refine ⟨fun g hg => ?_, ⟨(τ : rationalPoints _), ?_, fun hτ => ?_⟩⟩
    · rw [MulAction.mem_stabilizer_iff]
      ext z
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [D.base.apartment.mem_pointwiseFixer.1 hg w hw]
        exact hw
      · intro hz
        exact ⟨z, hz, D.base.apartment.mem_pointwiseFixer.1 hg z hz⟩
    · rw [MulAction.mem_stabilizer_iff, normalizer_smul_image_apartmentMap, hR.smul_eq]
    · exact hR.smul_ne hN2 ((D.base.normalizer_mem_pointwiseFixer_iff τ C).1 hτ y hR.mem)

end Langlands.Geometry.Building
