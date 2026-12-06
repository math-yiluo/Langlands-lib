import Langlands.Analysis.Local.CompactFactorizationHaarPacking
import Langlands.Global.AdelicGLBorelHaar
import Langlands.Global.AdelicGLRationalIwasawaBounds
import Langlands.Global.AdelicGroupHaarMeasure

/-! # Counting rational Borel cosets in adelic Iwasawa bands -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear NumberField Set _root_.AlgebraicGeometry
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open _root_.Topology
open Langlands.CompactFactorization
open RankinSelbergGlobal.AdelicDiagonalUnipotentModulus (diagonalModulus)
open scoped NNReal ENNReal Pointwise

universe u v

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

local notation "G" => AdelicGL F r
local notation "B" => upperTriangularSubgroup r (Adeles F)
local notation "B₀" => upperTriangularSubgroup r F
local notation "K₀" => standardCompact F r
local notation "Γ" => MonoidHom.range (AdelicGL.rational F r)

section RationalDiscreteness

open CategoryTheory
open scoped CategoryTheory.MonObj

private abbrev Scheme := GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)

local instance : IsAffine (Scheme F r).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance : Smooth (Scheme F r).X.hom := GroupScheme.GeneralLinear.smoothStatement _ _
private theorem adelicGL_t2Space : T2Space G :=
  (GeneralLinearGroupPoints.adelicHomeomorph F r).symm.toHomeomorph.isEmbedding.t2Space
private theorem adelicGL_secondCountableTopology : SecondCountableTopology G :=
  (GeneralLinearGroupPoints.adelicHomeomorph F r).symm.toHomeomorph.secondCountableTopology

private theorem isDiscrete_rational_range : IsDiscrete (Γ : Set G) := by
  let e := GeneralLinearGroupPoints.adelicHomeomorph F r
  let e₀ := GeneralLinearGroupPoints.rationalEquiv F r
  have himage : e '' (AdelicGroupPoints.rationalSubgroup F (Scheme F r) : Set _) =
      (Γ : Set G) := by
    ext g
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e₀ x, (GeneralLinearGroupPoints.adelicHomeomorph_rational F r x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨e₀.symm x, rfl⟩, ?_⟩
      rw [GeneralLinearGroupPoints.adelicHomeomorph_rational]
      simp [e₀]
  rw [← himage]
  exact (AdelicGroupPoints.isDiscrete_rationalSubgroup F (Scheme F r)).image
    e.toHomeomorph.isInducing

end RationalDiscreteness

attribute [local instance] adelicGL_t2Space adelicGL_secondCountableTopology

private local instance : LocallyCompactSpace B := (isClosed_adelicUpperTriangular F r).locallyCompactSpace
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩

private theorem exists_rationalBorel (eta : Subgroup.comap (B : Subgroup G).subtype Γ) :
    ∃ b : B₀, rationalUpperTriangular F r b = eta.val := by
  obtain ⟨b, hb⟩ := eta.property
  refine ⟨⟨b, ?_⟩, Subtype.ext hb⟩
  intro j i hji
  have h := eta.val.property hji
  change (((B : Subgroup G).subtype eta.val) j i : Adeles F) = 0 at h
  rw [← hb, AdelicGL.rational_apply] at h
  exact (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F) (h.trans (map_zero _).symm)

local notation:max "valℝ" x:arg => (((x : ℝ≥0ˣ) : ℝ≥0) : ℝ)

private theorem valℝ_pos (x : ℝ≥0ˣ) : 0 < valℝ x :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr x.ne_zero)

private theorem log_val_mul (x y : ℝ≥0ˣ) :
    Real.log (valℝ (x * y)) = Real.log (valℝ x) + Real.log (valℝ y) := by
  rw [Units.val_mul, NNReal.coe_mul, Real.log_mul (valℝ_pos x).ne' (valℝ_pos y).ne']

private theorem continuous_iwasawaLog (j : Fin r) :
    Continuous (fun g => iwasawaLog F r g j) := by
  exact (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuous_iwasawaNorm F r j))).log (fun g => (valℝ_pos (iwasawaNorm F r j g)).ne')

private theorem log_norm_mul_borelDiagonal_inv (q : B) (d : Fin r → Ideles F) (j : Fin r) :
    Real.log (valℝ (upperTriangularNorm F r j (q * (borelDiagonal F r d)⁻¹))) =
      Real.log (valℝ (upperTriangularNorm F r j q)) -
      Real.log (valℝ (IdeleAbsoluteValue.full F (d j))) := by
  have hd : upperTriangularNorm F r j (borelDiagonal F r d) = IdeleAbsoluteValue.full F (d j) := by
    change IdeleAbsoluteValue.full F (upperTriangularDiagonal F r (borelDiagonal F r d) j) = _
    rw [upperTriangularDiagonal_borelDiagonal]
  rw [map_mul, map_inv, hd, log_val_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    Real.log_inv, sub_eq_add_neg]

/-- The number of distinct rational Borel cosets in an Iwasawa log band is
bounded by a constant times the inverse diagonal modulus of the band's center. -/
def AdelicBorelBandCountingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (r : ℕ) (radius : ℝ),
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {α : Type v} [Fintype α] (rep : α → RationalGL F r),
        (Function.Injective fun p : (upperTriangularSubgroup r F) × α => p.1.val * rep p.2) →
        ∀ d : Fin r → Ideles F,
          (∀ i j, |iwasawaLog F r (AdelicGL.rational F r (rep i)) j -
            Real.log (valℝ (IdeleAbsoluteValue.full F (d j)))| ≤ radius) →
          (Fintype.card α : ℝ≥0∞) ≤ C * ((diagonalModulus F r d : ℝ≥0) : ℝ≥0∞)⁻¹

private theorem adelicBorelBandCounting_aux (radius : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {α : Type v} [Fintype α] (rep : α → RationalGL F r),
        (Function.Injective fun p : B₀ × α => p.1.val * rep p.2) →
        ∀ d : Fin r → Ideles F,
          (∀ i j, |iwasawaLog F r (AdelicGL.rational F r (rep i)) j -
            Real.log (valℝ (IdeleAbsoluteValue.full F (d j)))| ≤ radius) →
          (Fintype.card α : ℝ≥0∞) ≤ C * ((diagonalModulus F r d : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  let μ : Measure G := haar
  let ν : Measure B := haar
  have : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology (B : Set G))
  have : ν.InnerRegular := by
    change (haar : Measure B).InnerRegular
    infer_instance
  have hfac (g : G) : ∃ q ∈ B, ∃ k ∈ K₀, g = q * k := by
    obtain ⟨q, k, h, hq, hk⟩ := exists_isStandardIwasawaFactorization F r g
    exact ⟨q, hq, k, hk, h⟩
  obtain ⟨V, hV, _, C, hC, hpack⟩ := compactFactorizationHaarPacking.{u, v}
    Γ (isDiscrete_rational_range F r) B K₀ (isClosed_adelicUpperTriangular F r)
    (isCompact_standardCompact F r) hfac μ ν
  let S : Set G := (K₀ : Set G) * V
  have hS : IsCompact S := (isCompact_standardCompact F r).mul hV
  obtain ⟨M, hM⟩ := (isCompact_iUnion (fun j : Fin r =>
    hS.image (continuous_iwasawaLog F r j).abs)).bddAbove
  obtain ⟨W, hW, hreduce⟩ := exists_isCompact_borelBandCover F r
    (Real.exp (-(radius + M))) (Real.exp (radius + M)) (Real.exp_pos _)
  refine ⟨C * ν W, ENNReal.mul_ne_top hC (hW.measure_lt_top (μ := ν)).ne, ?_⟩
  intro α _ rep hrep d hband
  let rep' (i : α) : Γ := ⟨AdelicGL.rational F r (rep i), ⟨rep i, rfl⟩⟩
  have hrep' : Function.Injective fun p : (Subgroup.comap (B : Subgroup G).subtype Γ) × α =>
      ((p.1.val : B) : G) * (rep' p.2 : G) := by
    rintro ⟨eta, i⟩ ⟨eta', i'⟩ h
    obtain ⟨b, hb⟩ := exists_rationalBorel F r eta
    obtain ⟨b', hb'⟩ := exists_rationalBorel F r eta'
    have he : (b, i) = (b', i') := hrep (AdelicGL.rational_injective F r (by
      change AdelicGL.rational F r (b.val * rep i) = AdelicGL.rational F r (b'.val * rep i')
      rw [map_mul, map_mul]
      change (eta.val : G) * AdelicGL.rational F r (rep i) =
        (eta'.val : G) * AdelicGL.rational F r (rep i') at h
      rwa [← hb, ← hb'] at h))
    have hi : i = i' := congrArg Prod.snd he
    obtain rfl : b = b' := congrArg Prod.fst he
    exact Prod.ext (Subtype.ext (hb.symm.trans hb')) hi
  let a := borelDiagonal F r d
  have hWa : IsCompact (W * {a}) := hW.mul isCompact_singleton
  calc
    _ ≤ C * ν (W * {a}) := hpack rep' hrep' _ hWa (by
      intro q k i x hx hqx
      obtain ⟨b, hb, k', hk', hrepx⟩ := hfac (rep' i)
      let b' : B := ⟨b, hb⟩
      let k'' : K₀ := ⟨k', hk'⟩
      have hn (j : Fin r) : Real.log (valℝ (upperTriangularNorm F r j q)) =
          iwasawaLog F r (rep' i) j + iwasawaLog F r (k' * x) j := by
        change (rep' i : G) = (b' : G) * (k'' : G) at hrepx
        simp only [iwasawaLog, hrepx, iwasawaNorm_borel_mul_compact]
        rw [← iwasawaNorm_borel_mul_compact F r j q k, hqx, hrepx, mul_assoc,
          iwasawaNorm_mul_left, log_val_mul]
      obtain ⟨eta, heta⟩ := hreduce (q * a⁻¹) (by
        intro j
        have hlog : Real.log (valℝ (upperTriangularNorm F r j (q * a⁻¹))) =
            (iwasawaLog F r (rep' i) j - Real.log (valℝ (IdeleAbsoluteValue.full F (d j)))) +
              iwasawaLog F r (k' * x) j := by
          rw [log_norm_mul_borelDiagonal_inv, hn]
          ring
        have hkx : |iwasawaLog F r (k' * x) j| ≤ M := hM (Set.mem_iUnion.mpr
          ⟨j, k' * x, Set.mul_mem_mul hk' hx, rfl⟩)
        have hdiff := (abs_add_le
          (iwasawaLog F r (rep' i) j - Real.log (valℝ (IdeleAbsoluteValue.full F (d j))))
          (iwasawaLog F r (k' * x) j)).trans (add_le_add (hband i j) hkx)
        rw [← hlog] at hdiff
        have hp := valℝ_pos (upperTriangularNorm F r j (q * a⁻¹))
        exact ⟨(Real.le_log_iff_exp_le hp).mp (abs_le.mp hdiff).1,
          (Real.log_le_iff_le_exp hp).mp (abs_le.mp hdiff).2⟩)
      refine ⟨⟨rationalUpperTriangular F r eta, ⟨eta.val, rfl⟩⟩, ?_⟩
      have hz := Set.mul_mem_mul heta (Set.mem_singleton a)
      simpa [mul_assoc] using hz)
    _ = _ := by
      rw [measure_mul_borelDiagonal F r ν hW.measurableSet d]
      ac_rfl

theorem adelicBorelBandCounting : AdelicBorelBandCountingStatement.{u, v} :=
  fun F _ _ r radius => adelicBorelBandCounting_aux F r radius

end Langlands.Global.PrimitiveAdelicHeight
