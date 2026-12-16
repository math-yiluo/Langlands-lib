import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSection
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Correspondence Langlands.Unramified Langlands.GeneralLinear
open Langlands.Conductor.UnramifiedPrincipalSeries
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

section Local
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "π₀" => F.canonicalTopologicalData.uniformizerUnit
local notation "hπ" => uniformizerUnit_isUniformizingElement F
local notation "B" => Borel (F := F.Carrier) 1
local notation "K" => sphericalOpenSubgroup F 1
local notation "Chars" => Fin 2 → F.Carrierˣ →* ℂˣ

private theorem hcard : IsResidueCardinality (F := F.Carrier)
    F.canonicalTopologicalData.residueCardinality := rfl

/-- Normalized Borel multiplier for a pair of characters, possibly ramified. -/
def borelMultiplier (χ : Chars) (b : B) : ℂˣ :=
  halfModulusCharacter hπ 1 (hcard F) b * ∏ i, χ i (diagonalUnit 1 i b)

/-- Uniformizer parameters of the pair. -/
def borelParameters (χ : Chars) : Pair := fun i => χ i π₀

private def diagonalBorel (d : Fin 2 → F.Carrierˣ) : B :=
  ⟨Iwasawa.diagonalUnits d, by
    change (Matrix.diagonal fun i => (d i : F.Carrier)).IsUpperTriangular
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)⟩

private theorem diagonal_integral (d : Fin 2 → F.Carrierˣ) (hd : ∀ i, ord hπ (d i) = 0) :
    (diagonalBorel F d).val ∈ K := by
  have he (a : Fin 2 → F.Carrierˣ) (ha : ∀ i, ord hπ (a i) = 0) (i j) :
      Iwasawa.diagonalUnits a i j ∈ (ValuativeRel.valuation F.Carrier).integer := by
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
    split
    · exact ((ord_eq_zero_iff hπ _).mp (ha i)).le
    · exact Subring.zero_mem _
  apply (Conductor.mem_integralSubgroup _ 1 (Iwasawa.diagonalUnits d)).mpr
  refine ⟨he d hd, ?_⟩
  rw [← map_inv]
  apply he
  intro i
  have h := ord_mul hπ (d i)⁻¹ (d i)
  change ord hπ (d i)⁻¹ = 0
  rw [inv_mul_cancel, ord_one, hd, add_zero] at h
  exact h.symm

/-- Each multiplier is its unramified part times the multiplier of an
integral diagonal matrix. -/
theorem borelMultiplier_split (χ : Chars) (b : B) :
    ∃ d : B, d.val ∈ K ∧ borelMultiplier F χ b =
      sectionCharacter F (borelParameters F χ) b * borelMultiplier F χ d := by
  let a := fun i => diagonalUnit 1 i b
  let d := fun i => (π₀ ^ ord hπ (a i))⁻¹ * a i
  have had (i) : π₀ ^ ord hπ (a i) * d i = a i := mul_inv_cancel_left _ _
  have hd (i) : ord hπ (d i) = 0 := by
    have h := congrArg (ord hπ) (had i)
    rw [ord_mul, ord_zpow, ord_uniformizer, mul_one] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have he (i) : diagonalUnit 1 i (diagonalBorel F d) = d i := by
    apply Units.ext
    exact Matrix.diagonal_apply_eq _ i
  have hm : halfModulusCharacter hπ 1 (hcard F) (diagonalBorel F d) = 1 := by
    simp [halfModulusCharacter, modulusExponent, he, hd, zpowersHom]
  refine ⟨diagonalBorel F d, diagonal_integral F d hd, ?_⟩
  unfold borelMultiplier sectionCharacter normalizedCharacter
  rw [MonoidHom.mul_apply, hm, one_mul, inducingCharacter_apply, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [he]
  exact (congrArg (χ i) (had i)).symm.trans (by rw [map_mul, map_zpow]; rfl)

private theorem multiplier_unramified {χ : Chars} {φ : GeneralLinear 2 F.Carrier → ℂ}
    (hφ : ∀ (b : B) g, φ (b.val * g) = (borelMultiplier F χ b : ℂ) * φ g)
    (hk : ∀ (k : K) g, φ (g * k.val) = φ g) :
    IsSphericalBorelSection F (borelParameters F χ) φ := by
  refine ⟨fun b g => ?_, hk⟩
  obtain ⟨d, hd, hm⟩ := borelMultiplier_split F χ b
  have h1 : (borelMultiplier F χ d : ℂ) * φ 1 = φ 1 := by
    rw [← hφ, mul_one, ← one_mul d.val]
    exact hk ⟨d.val, hd⟩ 1
  obtain ⟨e, k, rfl⟩ := exists_borel_integral 1 g
  rw [hφ, hm, Units.val_mul, hk k, ← mul_one e.val, hφ e 1, mul_assoc, mul_left_comm _ (borelMultiplier F χ e : ℂ), h1]
  rfl

end Local

open Langlands.Global CompletionPadic
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdelicGL F 2

/-- Smoothing at a finite place removes any unit factors from the
transformation law, including the case in which the image is zero. -/
theorem ordinarySection_of_multiplier {v : FinitePlace F} {φ : A → ℂ}
    {χ : Fin 2 → (padicField v).Carrierˣ →* ℂˣ}
    (hφ : ∀ (b : Borel (F := (padicField v).Carrier) 1) x,
      φ (sectionPlace v b.val * x) = (borelMultiplier (padicField v) χ b : ℂ) * φ x)
    (hk : ∀ (k : sphericalOpenSubgroup (padicField v) 1) x, φ (x * sectionPlace v k.val) = φ x) :
    IsOrdinarySectionAt v (borelParameters (padicField v) χ) φ := by
  refine ⟨fun b x => ?_, hk⟩
  let a := FiniteAdelicGL.localProjection F 2 v (AdelicGL.finite F 2 x)
  let y := (sectionPlace v a)⁻¹ * x
  have hy : FiniteAdelicGL.localProjection F 2 v (AdelicGL.finite F 2 y) = 1 := by
    change FiniteAdelicGL.localProjection F 2 v (AdelicGL.finite F 2
      ((AdelicGL.ofFinite F 2 (FiniteAdelicGL.localInclusion F 2 v a))⁻¹ * x)) = 1
    rw [map_mul, map_inv, AdelicGL.finite_ofFinite, map_mul, map_inv,
      FiniteAdelicGL.localProjection_localInclusion]
    exact inv_mul_cancel a
  have hc (g : FiniteLocalGL F 2 v) : y * sectionPlace v g = sectionPlace v g * y :=
    RankinSelbergGlobal.UnramifiedWhittaker.ofFinite_localInclusion_comm F v y hy g
  let ψ := fun g => φ (sectionPlace v g * y)
  have hψ : IsSphericalBorelSection (padicField v) (borelParameters (padicField v) χ) ψ := by
    apply multiplier_unramified
    · intro c g
      unfold ψ
      rw [map_mul, mul_assoc, hφ]
    · intro k g
      unfold ψ
      rw [map_mul, mul_assoc, ← hc, ← mul_assoc, hk]
  have he := hψ.1 b a
  simpa only [ψ, map_mul, mul_assoc, y, mul_inv_cancel_left] using! he

end Langlands.KazhdanPatterson.RankTwoMoments
