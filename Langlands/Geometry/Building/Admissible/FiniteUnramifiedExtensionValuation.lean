import Langlands.Geometry.Building.UnramifiedQuasiSplitReduction
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings
import Langlands.AlgebraicGeometry.AlgebraicSpace.HenselianFiniteExtensionPointEmbeddingProof
import Langlands.AlgebraicGeometry.PointTopology.HenselianValuationRingProof
import Langlands.GroupScheme.Rational.SpectralTorusNormKernelBoundedness

/-! # Valuation rings of finite extensions of the maximal unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open IsLocalRing Langlands.LocalGalois Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
    [FiniteDimensional (inertiaFixedField F) L]

local notation "Kᵘʳ" => inertiaFixedField F

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

private local instance : Algebra F L := ((algebraMap Kᵘʳ L).comp (algebraMap F Kᵘʳ)).toAlgebra
private local instance : IsScalarTower F Kᵘʳ L := IsScalarTower.of_algebraMap_eq' rfl
private local instance : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.trans F Kᵘʳ L

local notation "wK" => spectralValuation F Kᵘʳ
local notation "wL" => spectralValuation F L

private theorem spectral_comap : (wL).comap (algebraMap Kᵘʳ L) = wK := by
  apply Valuation.ext
  intro x
  exact LocalField.spectralValuation_algHom F Kᵘʳ L (IsScalarTower.toAlgHom F Kᵘʳ L) x

omit [FiniteDimensional Kᵘʳ L] in
private theorem valuationHasExtension_of_pow
    (v : Valuation L (WithZero (Multiplicative ℤ))) (e : ℕ)
    (he : ∀ a : Kᵘʳ, v (algebraMap Kᵘʳ L a) = valuation F a ^ e) :
    (valuation F).HasExtension v := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simpa using he 0
  refine ⟨Valuation.isEquiv_iff_val_le_one.mpr fun {x} => ?_⟩
  rw [Valuation.comap_apply, he, pow_le_one_iff_of_nonneg zero_le he0]

private theorem valuationSubring_eq_spectral_of_pow
    (v : Valuation L (WithZero (Multiplicative ℤ))) (e : ℕ)
    (he : ∀ a : Kᵘʳ, v (algebraMap Kᵘʳ L a) = valuation F a ^ e) :
    v.valuationSubring = (wL).valuationSubring := by
  let : (valuation F).HasExtension v := valuationHasExtension_of_pow F L v e he
  let : (NormedField.valuation (K := F)).HasExtension (valuation F) := by
    have hbase : (NormedField.valuation (K := F)).IsEquiv
        ((wK).comap (algebraMap F Kᵘʳ)) := Valuation.HasExtension.val_isEquiv_comap
    have hfix := valuation_isEquiv F
    rw [fixedFieldValuation_eq_spectralValuation] at hfix
    exact ⟨hbase.trans (hfix.comap _).symm⟩
  let : (NormedField.valuation (K := F)).HasExtension v :=
    Valuation.HasExtension.comp _ (valuation F) v
  have hincl : (wL).valuationSubring ≤ v.valuationSubring := by
    intro a ha
    have hint := spectral_integral F L ⟨a, ha⟩
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (hint.tower_top (A := v.valuationSubring))
    change (b : L) = a at hb
    exact hb ▸ b.property
  obtain ⟨π, hπ⟩ := valuation_surjective F
    (WithZero.exp (-1 : ℤ))
  have hπlt : valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hπ0 : π ≠ 0 := by
    apply (valuation F).ne_zero_iff.mp
    rw [hπ]
    exact WithZero.exp_ne_zero
  let p := algebraMap Kᵘʳ L π
  have hp : v p < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff (valuation F) v π).mpr hπlt
  have hp0 : v p ≠ 0 := v.ne_zero_iff.mpr ((map_ne_zero (algebraMap Kᵘʳ L)).mpr hπ0)
  apply le_antisymm ?_ hincl
  intro x hx
  rw [Valuation.mem_valuationSubring_iff] at hx ⊢
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (wL p)⁻¹ h
  have hy : p⁻¹ * (x⁻¹) ^ n ∈ (wL).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀, map_pow, map_inv₀, inv_pow]
    apply (mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans h) n)).2
    simpa only [one_mul] using hn.le
  have hval : v (p⁻¹ * (x⁻¹) ^ n) ≤ 1 := hincl hy
  have hx0 : v x ≠ 0 := v.ne_zero_iff.mpr (fun hx => by simp [hx] at h)
  rw [map_mul, map_inv₀, map_pow, map_inv₀] at hval
  have hinv : 1 ≤ (v x)⁻¹ := (one_le_inv₀ (pos_iff_ne_zero.mpr hx0)).2 hx
  have hp' : 1 < (v p)⁻¹ := (one_lt_inv₀ (pos_iff_ne_zero.mpr hp0)).2 hp
  exact (not_lt_of_ge hval) (hp'.trans_le (le_mul_of_one_le_right' (one_le_pow₀ hinv)))

private theorem spectral_henselian : HenselianLocalRing (wL).valuationSubring := by
  let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField F L
  let : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := F) (L := L))
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  have h : IsHenselianValuedField L :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteExtensionEmbedding.isHenselianValuedField_extension
      (CompleteHenselian.isHenselianValuedField_of_isUltrametricDist (K := F))
  exact (henselianIffValuationRingHenselian L (wL).valuationSubring.toSubring
    (fun _ => Iff.rfl)).mp h

private theorem spectral_residue_isAlgClosed :
    IsAlgClosed (ResidueField (wL).valuationSubring) := by
  let : (wK).HasExtension wL := ⟨by
    rw [spectral_comap F L]
    rfl⟩
  let : IsScalarTower (baseIntegers F) (wK).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap F L (a : F) = algebraMap Kᵘʳ L (algebraMap F Kᵘʳ (a : F))
      exact IsScalarTower.algebraMap_apply F Kᵘʳ L a
  let : Algebra.IsIntegral (wK).valuationSubring (wL).valuationSubring := ⟨fun x =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (wK).valuationSubring (wL).valuationSubring L)
      (IsFractionRing.injective (wL).valuationSubring L)).mp
        ((spectral_integral F L x).tower_top (A := (wK).valuationSubring))⟩
  let : Algebra.IsIntegral (ResidueField (wK).valuationSubring)
      (ResidueField (wL).valuationSubring) := ⟨fun x => by
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact IsIntegral.map_of_comp_eq (residue (wK).valuationSubring) (residue (wL).valuationSubring)
      rfl (Algebra.IsIntegral.isIntegral a (R := (wK).valuationSubring))⟩
  let : IsAlgClosed (ResidueField (wK).valuationSubring) := by
    have hfix := valuation_isEquiv F
    rw [fixedFieldValuation_eq_spectralValuation] at hfix
    rw [← (Valuation.isEquiv_iff_valuationSubring _ _).mp hfix]
    exact residueField_isAlgClosed F
  exact IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ResidueField (wK).valuationSubring) (K := ResidueField (wL).valuationSubring)))

/-- Every finite extension with the given valuation normalization is strictly Henselian. -/
theorem valuationSubring_henselian_and_residue_isAlgClosed_of_pow
    (v : Valuation L (WithZero (Multiplicative ℤ))) (e : ℕ)
    (he : ∀ a : Kᵘʳ, v (algebraMap Kᵘʳ L a) = valuation F a ^ e) :
    HenselianLocalRing v.valuationSubring ∧ IsAlgClosed (ResidueField v.valuationSubring) := by
  rw [valuationSubring_eq_spectral_of_pow F L v e he]
  exact ⟨spectral_henselian F L, spectral_residue_isAlgClosed F L⟩

/-- The rational-character unit locus of a torus is bounded in the supplied valuation. -/
theorem isAlgebraicallyBounded_characterUnitLocus_of_pow
    (v : Valuation L (WithZero (Multiplicative ℤ))) [ValuativeRel L] [v.Compatible]
    (e : ℕ) (he : ∀ a : Kᵘʳ, v (algebraMap Kᵘʳ L a) = valuation F a ^ e)
    (T : GroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left] (hT : IsTorus T) :
    IsAlgebraicallyBounded L T.X
      {p | ∀ χ : rationalCharacters T, v (rationalCharacterEval χ p : L) = 1} := by
  have hv := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (valuationSubring_eq_spectral_of_pow F L v e he)
  have hb := isAlgebraicallyBounded_spectralCharacterUnitLocus (F := F) T hT
  intro f
  obtain ⟨c, hc, hbound⟩ := hb f
  refine ⟨c, hc, fun p hp => ?_⟩
  have hp' : p ∈ spectralCharacterUnitLocus F L T :=
    fun χ => (hv.eq_one_iff_eq_one).mp (hp χ)
  have h := hbound p hp'
  change wL _ ≤ wL _ at h
  exact (v.vle_iff_le).mpr ((hv _ _).mpr h)

end Langlands.Geometry.Building.MaximalUnramified
