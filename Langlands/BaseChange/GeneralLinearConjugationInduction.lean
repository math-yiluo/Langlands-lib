import Langlands.BaseChange.GeneralLinearConjugationDescent
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.BaseChange.GeneralLinearRationalXiSpherical
import Langlands.BaseChange.WeylTorusConjugationIntegral
import Langlands.BaseChange.RegularSemisimpleLevi
import Langlands.BaseChange.LeviBlockCentralizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactProof

/-!
# Conjugation integrals of `Ξ` on rational maximal tori of `GL_n(F)`

For Harish-Chandra's function `Ξ` of `GL_n(F)` in matrix coordinates (`glXi`) and the Haar
measure giving `GL_n(𝒪)` volume one (`glHaar`), `glConjugationBound` proves, from the
constant-term estimate on two-block Levis (`GLTwoBlockConstantTerm`), that on every rational
maximal torus `T` there are `d, C, e ≥ 0` with
`∫ Ξ(y⁻¹ t y) (1 + σ(y))^(-d) dy ≤ C (1 + σ(t))^e / √|D(t)|` for all regular `t ∈ T`. The proof
is an induction on `n`: elliptic tori are handled by central translation and the compact case
`WeylTorus.exists_conjugation_lintegral_le`; other tori are conjugate into a two-block Levi and
descend by `lintegral_conj_leviEmbedding_le`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz
open Langlands.AlgebraicGeometry.PointTopology
open GeneralLinear JacquetLanglands

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- `GL_k` is smooth over `F`. -/
local instance glSmooth (k : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin k) (CommRingCat.of F)).X.hom :=
  (isConnectedReductive_generalLinear F (Fin k)).smooth

/-- The Borel σ-algebra on `GL_k(F)`. -/
@[reducible] def glMeasurableSpace (k : ℕ) : MeasurableSpace (GeneralLinear k F) := borel _

attribute [local instance] glMeasurableSpace

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The Borel σ-algebra on `GL_k(F)` is a Borel space structure. -/
theorem glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k F) := ⟨rfl⟩

attribute [local instance] glBorelSpace

section Data

/-- The standard integral points of `GL_k` form a compact subgroup. -/
theorem isCompact_glIntegralPoints (k : ℕ) :
    IsCompact ((GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin k)).integralPoints :
      Set (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin k) (CommRingCat.of F)))) := by
  obtain ⟨L, hL, hLc, -⟩ := generalLinearPacketCompact F k (GL.upperCocharacter F k)
    (GL.upperCocharacter_strictAnti F k)
  rw [← hL]
  exact hLc

/-- The standard integral points of `GL_k` and the upper Borel subgroup form an Iwasawa pair. -/
theorem isIwasawaPair_glIntegralPoints (k : ℕ) :
    IsIwasawaPair (standardParabolicPoints
      (GroupScheme.GeneralLinear.diagonalTorus (Fin k) (CommRingCat.of F))
      (GL.upperCocharacter F k) ∅)
      (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin k)).integralPoints :=
  (generalLinearIntegralCompact F k (GL.upperCocharacter F k)
    (GL.upperCocharacter_strictAnti F k)).2.1

/-- Harish-Chandra's spherical function `Ξ` of `GL_k(F)` in matrix coordinates, for the standard
integral points and the upper Borel subgroup. -/
def glXi (k : ℕ) (g : GeneralLinear k F) : ℝ :=
  rationalXi (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k)
    ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv k F).symm g)

/-- `Ξ` does not depend on the proofs of compactness and of the Iwasawa decomposition. -/
theorem rationalXi_symm_eq_glXi (k : ℕ)
    (hK : IsCompact ((GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin k)).integralPoints :
      Set (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin k) (CommRingCat.of F)))))
    (hI : IsIwasawaPair (standardParabolicPoints
      (GroupScheme.GeneralLinear.diagonalTorus (Fin k) (CommRingCat.of F))
      (GL.upperCocharacter F k) ∅)
      (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin k)).integralPoints)
    (g : GeneralLinear k F) :
    rationalXi hK hI ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv k F).symm g) =
      glXi F k g :=
  rfl

/-- The Haar measure on `GL_k(F)` giving `GL_k(𝒪)` volume one. -/
def glHaar (k : ℕ) : Measure (GeneralLinear k F) :=
  Measure.haarMeasure ⟨⟨TwistedVanDijk.integralGL F k, TwistedVanDijk.isCompact_integralGL k⟩,
    by
      rw [(TwistedVanDijk.isOpen_integralGL (E := F) k).interior_eq]
      exact ⟨1, (TwistedVanDijk.integralGL F k).one_mem⟩⟩

instance glHaar_isHaarMeasure (k : ℕ) : (glHaar F k).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance glHaar_sigmaFinite (k : ℕ) : SigmaFinite (glHaar F k) := inferInstance

theorem glHaar_integralGL (k : ℕ) : glHaar F k (TwistedVanDijk.integralGL F k) = 1 :=
  Measure.haarMeasure_self

/-- The conjugation integral `J_d(t) = ∫ Ξ(y⁻¹ t y) (1 + σ(y))^(-d) dy` on `GL_k(F)`. -/
def glConjIntegral (k : ℕ) (d : ℝ) (t : GeneralLinear k F) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (glXi F k (y⁻¹ * t * y) * (1 + matrixHeight F k y) ^ (-d)) ∂glHaar F k

end Data

variable {F}

section Basic

variable {k : ℕ}

theorem glXi_nonneg (g : GeneralLinear k F) : 0 ≤ glXi F k g := by
  exact generalLinearRationalXi_nonneg (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k) g

theorem continuous_glXi : Continuous (glXi F k) := by
  exact continuous_generalLinearRationalXi (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k)

theorem glXi_mul_mul {a b : GeneralLinear k F}
    (ha : a ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) k)
    (hb : b ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) k)
    (g : GeneralLinear k F) : glXi F k (a * g * b) = glXi F k g := by
  exact generalLinearRationalXi_mul_mul (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k) ha hb g

theorem glXi_inv (g : GeneralLinear k F) : glXi F k g⁻¹ = glXi F k g := by
  exact generalLinearRationalXi_inv (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k) g

theorem glXi_one : glXi F k 1 = 1 := by
  rw [glXi, map_one]
  exact rationalXi_one isOpen_standardIntegralPoints _ _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Integral matrices with integral inverse lie in `GL_k(𝒪)`. -/
theorem mem_integralRange_of_mem_integralGL {g : GeneralLinear k F}
    (hg : g ∈ TwistedVanDijk.integralGL F k) :
    g ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) k := by
  rw [TwistedVanDijk.integralGL, GeneralLinearGroup.mem_integralSubgroup] at hg
  let O := (ValuativeRel.valuation F).integer
  let A : Matrix (Fin k) (Fin k) O := fun i j => ⟨g i j, hg.1 i j⟩
  let C : Matrix (Fin k) (Fin k) O := fun i j => ⟨g⁻¹ i j, hg.2 i j⟩
  have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin k) (Fin k) O → _) :=
    fun M N h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have hA : O.subtype.mapMatrix A = g.val := rfl
  have hC : O.subtype.mapMatrix C = (g⁻¹).val := rfl
  have hAC : A * C = 1 := hinj (by rw [map_mul, hA, hC, map_one]; exact g.mul_inv)
  have hCA : C * A = 1 := hinj (by rw [map_mul, hA, hC, map_one]; exact g.inv_mul)
  exact ⟨⟨A, C, hAC, hCA⟩, Units.ext hA⟩

/-- `Ξ` is invariant under conjugation by `GL_k(𝒪)`. -/
theorem glXi_conj_integralGL {a : GeneralLinear k F} (ha : a ∈ TwistedVanDijk.integralGL F k)
    (g : GeneralLinear k F) : glXi F k (a⁻¹ * g * a) = glXi F k g :=
  glXi_mul_mul (mem_integralRange_of_mem_integralGL (inv_mem ha))
    (mem_integralRange_of_mem_integralGL ha) g

/-- `Ξ` is invariant under multiplication by central scalars: by the functional equation
`Ξ(z y) = Ξ(z) Ξ(y)`, and `Ξ(z)² = Ξ(z) Ξ(z⁻¹) = Ξ(1) = 1`. -/
theorem glXi_scalar_mul (a : Fˣ) (g : GeneralLinear k F) :
    glXi F k (GeneralLinear.scalar a * g) = glXi F k g := by
  set K₀ := GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) k
  have hK₀c : IsCompact (K₀ : Set (GeneralLinear k F)) :=
    CuspidalSupport.LeviAdmissibility.isCompact_integralRange k
  have hK₀o : IsOpen (K₀ : Set (GeneralLinear k F)) :=
    CuspidalSupport.LeviAdmissibility.isOpen_integralRange k
  have hK₀0 : glHaar F k K₀ ≠ 0 := (hK₀o.measure_pos (glHaar F k) ⟨1, K₀.one_mem⟩).ne'
  have hK₀top : glHaar F k K₀ ≠ ⊤ := hK₀c.measure_lt_top.ne
  have hcomm (x : GeneralLinear k F) : GeneralLinear.scalar a * x = x * GeneralLinear.scalar a :=
    (Subgroup.mem_center_iff.mp (scalar_mem_center F k a) x).symm
  -- `Ξ(z y) = Ξ(z) Ξ(y)` for the central `z`.
  have hmult (y : GeneralLinear k F) :
      glXi F k (GeneralLinear.scalar a * y) =
        glXi F k (GeneralLinear.scalar a) * glXi F k y := by
    have hfe := setLIntegral_generalLinearRationalXi_mul_mul
      (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k) (glHaar F k)
      (GeneralLinear.scalar a) y
    have hconst : ∫⁻ x in (K₀ : Set (GeneralLinear k F)),
        ENNReal.ofReal (rationalXi (isCompact_glIntegralPoints F k)
          (isIwasawaPair_glIntegralPoints F k)
          ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv k F).symm
            (GeneralLinear.scalar a * x * y))) ∂glHaar F k =
        ∫⁻ _ in (K₀ : Set (GeneralLinear k F)),
          ENNReal.ofReal (glXi F k (GeneralLinear.scalar a * y)) ∂glHaar F k := by
      refine setLIntegral_congr_fun hK₀o.measurableSet fun x hx => ?_
      change ENNReal.ofReal (glXi F k (GeneralLinear.scalar a * x * y)) = _
      have hxy : GeneralLinear.scalar a * x * y = x * (GeneralLinear.scalar a * y) * 1 := by
        rw [hcomm x, mul_one, mul_assoc]
      rw [hxy, glXi_mul_mul hx K₀.one_mem]
    rw [hconst, setLIntegral_const] at hfe
    have h := (ENNReal.mul_left_inj hK₀0 hK₀top).mp (hfe.trans (mul_comm _ _))
    exact (ENNReal.ofReal_eq_ofReal_iff (glXi_nonneg _)
      (mul_nonneg (glXi_nonneg _) (glXi_nonneg _))).mp h
  have hsq : glXi F k (GeneralLinear.scalar a) * glXi F k (GeneralLinear.scalar a) = 1 := by
    have h1 := hmult (GeneralLinear.scalar a)⁻¹
    rw [mul_inv_cancel, glXi_one, glXi_inv] at h1
    exact h1.symm
  have hz : glXi F k (GeneralLinear.scalar a) = 1 := by
    have h0 := glXi_nonneg (k := k) (GeneralLinear.scalar a)
    nlinarith
  rw [hmult, hz, one_mul]

end Basic

section Integrals

variable {k : ℕ}

theorem one_add_matrixHeight_pos (y : GeneralLinear k F) : 0 < 1 + matrixHeight F k y := by
  have := matrixHeight_nonneg (F := F) y
  positivity

/-- **Conjugating the element.** `J_d(g t g⁻¹) ≤ (1 + σ(g))^d J_d(t)` for `d ≥ 0`. -/
theorem glConjIntegral_conj_le {d : ℝ} (hd : 0 ≤ d) (g t : GeneralLinear k F) :
    glConjIntegral F k d (g * t * g⁻¹) ≤
      ENNReal.ofReal ((1 + matrixHeight F k g) ^ d) * glConjIntegral F k d t := by
  unfold glConjIntegral
  rw [← lintegral_mul_left_eq_self (fun y => ENNReal.ofReal (glXi F k (y⁻¹ * (g * t * g⁻¹) * y) *
    (1 + matrixHeight F k y) ^ (-d))) g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hconj : (g * y)⁻¹ * (g * t * g⁻¹) * (g * y) = y⁻¹ * t * y := by group
  simp only [hconj]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (one_add_matrixHeight_pos g).le _)]
  apply ENNReal.ofReal_le_ofReal
  have hw : (1 + matrixHeight F k (g * y)) ^ (-d) ≤
      (1 + matrixHeight F k g) ^ d * (1 + matrixHeight F k y) ^ (-d) := by
    refine one_add_rpow_neg_le_of_le_mul (matrixHeight_nonneg _) (matrixHeight_nonneg _) hd ?_
    have h1 := matrixHeight_mul_le (F := F) g⁻¹ (g * y)
    rw [inv_mul_cancel_left] at h1
    have h2 : matrixHeight F k g⁻¹ = matrixHeight F k g := by
      rw [matrixHeight, matrixHeight, inv_inv, max_comm]
    have h3 := matrixHeight_nonneg (F := F) g
    have h4 := matrixHeight_nonneg (F := F) (g * y)
    nlinarith
  have h0 := glXi_nonneg (y⁻¹ * t * y)
  calc glXi F k (y⁻¹ * t * y) * (1 + matrixHeight F k (g * y)) ^ (-d)
      ≤ glXi F k (y⁻¹ * t * y) * ((1 + matrixHeight F k g) ^ d *
          (1 + matrixHeight F k y) ^ (-d)) := mul_le_mul_of_nonneg_left hw h0
    _ = _ := by ring

/-- `J_d(t)` decreases in `d`. -/
theorem glConjIntegral_anti {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) (t : GeneralLinear k F) :
    glConjIntegral F k d₂ t ≤ glConjIntegral F k d₁ t := by
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (glXi_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [matrixHeight_nonneg (F := F) y])
    (neg_le_neg h)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Central scalars do not change the Weyl discriminant. -/
theorem weylDiscriminant_scalar_mul (a : Fˣ) (x : GeneralLinear k F) :
    weylDiscriminant (GeneralLinear.scalar a * x) = weylDiscriminant x := by
  set s : GeneralLinear k F := GeneralLinear.scalar a
  have hc (M : Matrix (Fin k) (Fin k) F) : s.val * M = M * s.val := by
    ext i j
    simp [s, GeneralLinear.scalar, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      mul_comm]
  have hl : linearAdjoint (s * x) = linearAdjoint x := by
    apply LinearMap.ext
    intro A
    rw [linearAdjoint_apply, linearAdjoint_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
    calc s.val * x.val * A * ((x⁻¹).val * (s⁻¹).val)
        = s.val * (x.val * A * (x⁻¹).val) * (s⁻¹).val := by simp only [mul_assoc]
      _ = x.val * A * (x⁻¹).val * (s.val * (s⁻¹).val) := by rw [hc, mul_assoc]
      _ = x.val * A * (x⁻¹).val := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [weylDiscriminant, weylDiscriminant, hl]

/-- Central scalars do not change the conjugation integral. -/
theorem glConjIntegral_scalar_mul (d : ℝ) (a : Fˣ) (x : GeneralLinear k F) :
    glConjIntegral F k d (GeneralLinear.scalar a * x) = glConjIntegral F k d x := by
  refine lintegral_congr fun y => ?_
  have hcomm : y⁻¹ * (GeneralLinear.scalar a * x) * y =
      GeneralLinear.scalar a * (y⁻¹ * x * y) := by
    have h := (Subgroup.mem_center_iff.mp (scalar_mem_center F k a) y⁻¹)
    rw [← mul_assoc, h]
    simp only [mul_assoc]
  rw [hcomm, glXi_scalar_mul]

/-- **The elliptic case.** If a rational maximal torus `T` of `GL_k(F)` is the centralizer of a
regular elliptic element, there are `d ≥ 0` and `C ≥ 0` with `J_d(t) ≤ C / √|D(t)|` for every
regular `t ∈ T`. -/
theorem exists_glConjIntegral_le_of_regularElliptic (hk : 0 < k) (T : WeylTorus F k)
    {g₀ : GeneralLinear k F} (hg₀ : IsRegularElliptic g₀) (hgT : glCentralizer g₀ = T.val) :
    ∃ d C : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ ∀ t ∈ T.val, weylDiscriminant t ≠ 0 →
      glConjIntegral F k d t ≤ ENNReal.ofReal (C / Real.sqrt
        (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t))) := by
  obtain ⟨K, hKc, hcover⟩ := exists_isCompact_scalar_mul_glCentralizer hk g₀ hg₀
  let incl : glCentralizer g₀ → T.val := fun x => ⟨x.val, hgT ▸ x.property⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  obtain ⟨d, hd⟩ := exists_lintegral_generalLinearRationalXi_sq_lt_top
    (isCompact_glIntegralPoints F k) (isIwasawaPair_glIntegralPoints F k) hk (glHaar F k)
  obtain ⟨C, hC, hJ⟩ := T.exists_conjugation_lintegral_le hk (glHaar F k) (incl '' K)
    (hKc.image hincl) (glXi F k) continuous_glXi glXi_nonneg
    (fun a ha b hb g => glXi_mul_mul ha hb g) glXi_inv
    (setLIntegral_generalLinearRationalXi_mul_mul (isCompact_glIntegralPoints F k)
      (isIwasawaPair_glIntegralPoints F k) (glHaar F k)) (d : ℝ) (Nat.cast_nonneg d) hd
  refine ⟨d, C, Nat.cast_nonneg d, hC, fun t ht hD => ?_⟩
  obtain ⟨a, x, hxK, hx⟩ := hcover ⟨t, hgT ▸ ht⟩
  have ht' : t = GeneralLinear.scalar a * x.val := hx
  have hDx : weylDiscriminant t = weylDiscriminant x.val := by
    rw [ht', weylDiscriminant_scalar_mul]
  rw [ht', glConjIntegral_scalar_mul, ← ht', hDx]
  exact hJ (incl x) ⟨x, hxK, rfl⟩ (hDx ▸ hD)

end Integrals

section TwoBlock

open TwistedVanDijk
open Langlands.ProductLeviChamber (twoBlock)

attribute [local instance] TwistedVanDijk.unipotentSubgroup_secondCountable
  TwistedVanDijk.unipotentSubgroup_locallyCompact

variable {n k : ℕ} (hk : 0 < k) (hkn : k < n)

set_option hygiene false in
local notation "𝔹" => twoBlock n k hk hkn

/-- **Fubini on the Levi `GL_k × GL_{n-k}`.** Since `σ(m_i) ≤ σ(m)`,
`∫_M (1 + σ(m))^(-d) Ξ_k(m₀⁻¹ t₀ m₀) Ξ_{n-k}(m₁⁻¹ t₁ m₁) dm ≤ J_{d/2}(t₀) J_{d/2}(t₁)`. -/
theorem lintegral_twoBlock_le (d : ℝ) (hd : 0 ≤ d) (t : (𝔹).Levi F) :
    ∫⁻ m, ENNReal.ofReal
        ((1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-d) *
          (glXi F ((𝔹).size (0 : Fin 2)) ((m⁻¹ * t * m) (0 : Fin 2)) *
            glXi F ((𝔹).size (1 : Fin 2)) ((m⁻¹ * t * m) (1 : Fin 2))))
      ∂(Measure.pi fun i => glHaar F ((𝔹).size i)) ≤
    glConjIntegral F ((𝔹).size (0 : Fin 2)) (d / 2) (t (0 : Fin 2)) *
      glConjIntegral F ((𝔹).size (1 : Fin 2)) (d / 2) (t (1 : Fin 2)) := by
  let G : ∀ i : Fin 2, GeneralLinear ((𝔹).size i) F → ℝ≥0∞ := fun i y =>
    ENNReal.ofReal (glXi F ((𝔹).size i) (y⁻¹ * t i * y) *
      (1 + matrixHeight F ((𝔹).size i) y) ^ (-(d / 2)))
  have hGc (i : Fin 2) : Continuous (G i) := by
    have hpos : 0 < (𝔹).size i := (𝔹).positive i
    exact ENNReal.continuous_ofReal.comp
      ((continuous_glXi.comp ((continuous_inv.mul continuous_const).mul continuous_id)).mul
        ((continuous_const.add (continuous_matrixHeight_of_pos hpos)).rpow_const
          fun y => Or.inl (one_add_matrixHeight_pos y).ne'))
  have hpt (m : (𝔹).Levi F) :
      ENNReal.ofReal ((1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-d) *
          (glXi F ((𝔹).size (0 : Fin 2)) ((m⁻¹ * t * m) (0 : Fin 2)) *
            glXi F ((𝔹).size (1 : Fin 2)) ((m⁻¹ * t * m) (1 : Fin 2)))) ≤
        G 0 (m (0 : Fin 2)) * G 1 (m (1 : Fin 2)) := by
    simp only [G]
    rw [← ENNReal.ofReal_mul (mul_nonneg (glXi_nonneg _)
      (Real.rpow_nonneg (one_add_matrixHeight_pos _).le _))]
    apply ENNReal.ofReal_le_ofReal
    have ha := one_add_matrixHeight_pos ((𝔹).leviEmbedding F m)
    have hle (i : Fin 2) : (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) ≤
        (1 + matrixHeight F ((𝔹).size i) (m i)) ^ (-(d / 2)) :=
      Real.rpow_le_rpow_of_nonpos (one_add_matrixHeight_pos _)
        (by linarith [matrixHeight_le_leviEmbedding 𝔹 m i]) (by linarith)
    have hsplit : (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-d) =
        (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) *
          (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) := by
      rw [← Real.rpow_add ha]
      ring_nf
    have h0 := glXi_nonneg (k := (𝔹).size (0 : Fin 2))
      ((m (0 : Fin 2))⁻¹ * t (0 : Fin 2) * m (0 : Fin 2))
    have h1 := glXi_nonneg (k := (𝔹).size (1 : Fin 2))
      ((m (1 : Fin 2))⁻¹ * t (1 : Fin 2) * m (1 : Fin 2))
    have hp0 : 0 ≤ (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) :=
      Real.rpow_nonneg ha.le _
    change (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-d) *
        (glXi F ((𝔹).size (0 : Fin 2)) ((m (0 : Fin 2))⁻¹ * t (0 : Fin 2) * m (0 : Fin 2)) *
          glXi F ((𝔹).size (1 : Fin 2)) ((m (1 : Fin 2))⁻¹ * t (1 : Fin 2) * m (1 : Fin 2))) ≤ _
    rw [hsplit]
    calc (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) *
          (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2)) *
          (glXi F ((𝔹).size (0 : Fin 2)) ((m (0 : Fin 2))⁻¹ * t (0 : Fin 2) * m (0 : Fin 2)) *
            glXi F ((𝔹).size (1 : Fin 2)) ((m (1 : Fin 2))⁻¹ * t (1 : Fin 2) * m (1 : Fin 2)))
        = (glXi F ((𝔹).size (0 : Fin 2)) ((m (0 : Fin 2))⁻¹ * t (0 : Fin 2) * m (0 : Fin 2)) *
            (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2))) *
          (glXi F ((𝔹).size (1 : Fin 2)) ((m (1 : Fin 2))⁻¹ * t (1 : Fin 2) * m (1 : Fin 2)) *
            (1 + matrixHeight F n ((𝔹).leviEmbedding F m)) ^ (-(d / 2))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hle (0 : Fin 2)) h0)
          (mul_le_mul_of_nonneg_left (hle (1 : Fin 2)) h1) (mul_nonneg h1 hp0)
          (mul_nonneg h0 (Real.rpow_nonneg (one_add_matrixHeight_pos _).le _))
  have : ∀ i : Fin 2, SigmaFinite (glHaar F ((𝔹).size i)) := fun i => glHaar_sigmaFinite F _
  let : ∀ i : Fin 2, MeasurableSpace (GeneralLinear ((𝔹).size i) F) :=
    fun i => glMeasurableSpace F _
  have hmp := measurePreserving_piFinTwo (α := fun i : Fin 2 => GeneralLinear ((𝔹).size i) F)
    (m := fun i => glMeasurableSpace F ((𝔹).size i)) fun i => glHaar F ((𝔹).size i)
  calc _ ≤ ∫⁻ m, G 0 (m (0 : Fin 2)) * G 1 (m (1 : Fin 2)) ∂(Measure.pi fun i => glHaar F ((𝔹).size i)) :=
        lintegral_mono hpt
    _ = ∫⁻ p, G 0 p.1 * G 1 p.2 ∂((glHaar F ((𝔹).size (0 : Fin 2))).prod
          (glHaar F ((𝔹).size (1 : Fin 2)))) :=
        hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
          (fun p : GeneralLinear ((𝔹).size (0 : Fin 2)) F ×
            GeneralLinear ((𝔹).size (1 : Fin 2)) F => G 0 p.1 * G 1 p.2)
    _ = _ := lintegral_prod_mul (hGc 0).aemeasurable (hGc 1).aemeasurable

/-- The Haar measure on the Levi `GL_k × GL_{n-k}` with integral points of volume one. -/
theorem pi_glHaar_integral (B : BlockShape n) :
    (Measure.pi fun i => glHaar F (B.size i))
      {x : B.Levi F | ∀ i, x i ∈ TwistedVanDijk.integralGL F (B.size i)} = 1 := by
  have hset : {x : B.Levi F | ∀ i, x i ∈ TwistedVanDijk.integralGL F (B.size i)} =
      Set.univ.pi fun i => (TwistedVanDijk.integralGL F (B.size i) : Set _) := by
    ext x
    simp
  rw [hset, Measure.pi_pi]
  simp [glHaar_integralGL]

/-- **Two-block bound for conjugation integrals.** Given the constant-term estimate on the
two-block Levi, `J_{d+d'}(lev t) ≤ 2^d' (1 + σ(t))^d' c |D_rel(t)|^(-1/2) J_{d/2}(t₀) J_{d/2}(t₁)`. -/
theorem glConjIntegral_twoBlock_le {d d' c : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (hc : 0 ≤ c)
    (hC : ∀ x : (𝔹).Levi F,
      (NNReal.sqrt (LocalFieldData.leviModulus (LocalFieldData.ofInstances F)
          𝔹 x : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ v : (𝔹).unipotentSubgroup F,
          ENNReal.ofReal (glXi F n ((𝔹).leviEmbedding F x * v) *
            (1 + matrixHeight F n ((𝔹).leviEmbedding F x * v)) ^ (-d'))
          ∂orbitalDescentRadicalHaar (E := F) 𝔹 ≤
        ENNReal.ofReal (c * (glXi F ((𝔹).size (0 : Fin 2)) (x (0 : Fin 2)) *
          glXi F ((𝔹).size (1 : Fin 2)) (x (1 : Fin 2)))))
    (t : (𝔹).Levi F)
    (hD : relativeParabolicDiscriminant 𝔹 F t ≠ 0) :
    glConjIntegral F n (d + d') ((𝔹).leviEmbedding F t) ≤
      ENNReal.ofReal (2 ^ d' *
          (1 + matrixHeight F n ((𝔹).leviEmbedding F t)) ^ d' * c) *
        (((NNReal.sqrt (residueAbsoluteNNReal F
          (relativeParabolicDiscriminant 𝔹 F t)))⁻¹ : ℝ≥0) : ℝ≥0∞) *
        (glConjIntegral F ((𝔹).size (0 : Fin 2)) (d / 2) (t (0 : Fin 2)) *
          glConjIntegral F ((𝔹).size (1 : Fin 2)) (d / 2) (t (1 : Fin 2))) := by
  have hn : 0 < n := hk.trans hkn
  have h := lintegral_conj_leviEmbedding_le 𝔹 hn (le_refl 2) (glHaar F n) (glHaar_integralGL F n)
    (Measure.pi fun i => glHaar F ((𝔹).size i)) (pi_glHaar_integral 𝔹) (glXi F n) continuous_glXi
    glXi_nonneg (fun a ha g => glXi_conj_integralGL ha g) hd hd' hc
    (fun x => glXi F ((𝔹).size (0 : Fin 2)) (x (0 : Fin 2)) *
      glXi F ((𝔹).size (1 : Fin 2)) (x (1 : Fin 2))) hC t hD
  refine h.trans ?_
  gcongr
  exact lintegral_twoBlock_le hk hkn d hd t

end TwoBlock

section Torus

open Langlands.ProductLeviChamber (twoBlock)

variable {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Two-block structure of a nonelliptic torus.** If `T = Z(g₀)` with `g₀` regular semisimple and
not elliptic, then `T` is conjugate into a two-block Levi `GL_k × GL_{n-k}`: there are `g` and
rational maximal tori `T₀ ⊆ GL_k`, `T₁ ⊆ GL_{n-k}` such that every regular `t ∈ T` is
`g · diag(t₀, t₁) · g⁻¹` with `t_i ∈ T_i` regular. -/
theorem exists_twoBlock_of_not_regularElliptic (hn : 0 < n) (T : WeylTorus F n)
    {g₀ : GeneralLinear n F} (hg₀ : IsRegularSemisimple g₀) (hT : glCentralizer g₀ = T.val)
    (hell : ¬ IsRegularElliptic g₀) :
    ∃ (k : ℕ) (hk : 0 < k) (hkn : k < n) (g : GeneralLinear n F)
      (T₀ : WeylTorus F ((twoBlock n k hk hkn).size (0 : Fin 2)))
      (T₁ : WeylTorus F ((twoBlock n k hk hkn).size (1 : Fin 2))),
      ∀ t ∈ T.val, IsRegularSemisimple t → ∃ tM : (twoBlock n k hk hkn).Levi F,
        t = g * (twoBlock n k hk hkn).leviEmbedding F tM * g⁻¹ ∧
        tM (0 : Fin 2) ∈ T₀.val ∧ tM (1 : Fin 2) ∈ T₁.val ∧
        IsRegularSemisimple ((twoBlock n k hk hkn).leviEmbedding F tM) ∧
        ∀ i, IsRegularSemisimple (tM i) := by
  obtain ⟨k, hk, hkn, g, m, hgm, hm0, hm1, hcop⟩ :=
    exists_twoBlock_of_regularSemisimple_of_not_regularElliptic hn g₀ hg₀ hell
  refine ⟨k, hk, hkn, g, ⟨glCentralizer (m (0 : Fin 2)), m (0 : Fin 2), hm0.1, rfl⟩,
    ⟨glCentralizer (m (1 : Fin 2)), m (1 : Fin 2), hm1, rfl⟩, fun t ht hreg => ?_⟩
  have ht' : g⁻¹ * t * g ∈ glCentralizer ((twoBlock n k hk hkn).leviEmbedding F m) := by
    rw [← hT, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht
    rw [← hgm, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    calc g⁻¹ * t * g * (g⁻¹ * g₀ * g) = g⁻¹ * (t * g₀) * g := by group
      _ = g⁻¹ * (g₀ * t) * g := by rw [ht]
      _ = _ := by group
  obtain ⟨tM, htM⟩ := glCentralizer_le_leviSubgroup (twoBlock n k hk hkn) m hcop ht'
  have hmem := (leviEmbedding_mem_glCentralizer_iff (twoBlock n k hk hkn) m tM).mp
    (htM ▸ ht')
  have hregM : IsRegularSemisimple ((twoBlock n k hk hkn).leviEmbedding F tM) := by
    rw [htM]
    exact (isRegularSemisimple_conj_iff g t).mpr hreg
  refine ⟨tM, ?_, hmem (0 : Fin 2), hmem (1 : Fin 2), hregM, fun i => ?_⟩
  · rw [htM]
    group
  · have hsep := hregM
    unfold IsRegularSemisimple at hsep ⊢
    rw [charpoly_leviEmbedding] at hsep
    exact hsep.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end Torus

section Induction

/-- Rearranging the constants of the induction step. -/
private theorem induction_step_aux {a x c C₀ C₁ P' P₀ P₁ B' B₀ B₁ S' S₀ S₁ r r₀ r₁ : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (key : P' * P₀ * P₁ ≤ B' * S' * (B₀ * S₀) * (B₁ * S₁)) :
    a * (x * P' * c * r⁻¹ * (C₀ * P₀ / r₀ * (C₁ * P₁ / r₁))) ≤
      a * (x * c) * C₀ * C₁ * (B' * B₀ * B₁) * (S' * S₀ * S₁) / (r₀ * r₁ * r) := by
  have hK : 0 ≤ a * x * c * C₀ * C₁ * r⁻¹ * r₀⁻¹ * r₁⁻¹ := by positivity
  calc a * (x * P' * c * r⁻¹ * (C₀ * P₀ / r₀ * (C₁ * P₁ / r₁)))
      = (a * x * c * C₀ * C₁ * r⁻¹ * r₀⁻¹ * r₁⁻¹) * (P' * P₀ * P₁) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ ≤ (a * x * c * C₀ * C₁ * r⁻¹ * r₀⁻¹ * r₁⁻¹) * (B' * S' * (B₀ * S₀) * (B₁ * S₁)) :=
        mul_le_mul_of_nonneg_left key hK
    _ = _ := by
        rw [div_eq_mul_inv, mul_inv, mul_inv]
        ring

open Langlands.ProductLeviChamber (twoBlock)

variable (F) in
/-- The bound `J_d(t) ≤ C (1 + σ(t))^e / √|D(t)|` for the regular points of every rational
maximal torus of `GL_n(F)`. -/
def GLConjugationBound (n : ℕ) : Prop :=
  ∀ T : WeylTorus F n, ∃ d C e : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ 0 ≤ e ∧
    ∀ t ∈ T.val, IsRegularSemisimple t →
      glConjIntegral F n d t ≤ ENNReal.ofReal (C * (1 + matrixHeight F n t) ^ e /
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t)))

variable (F) in
/-- The constant-term estimate on the two-block Levis of `GL_n(F)`, in the form used by the
descent: `δ(x)^(1/2) ∫_U Ξ_n(x v) (1 + σ(x v))^(-d') dv ≤ c Ξ_k(x₀) Ξ_{n-k}(x₁)`. -/
def GLTwoBlockConstantTerm : Prop :=
  ∀ (n k : ℕ) (hk : 0 < k) (hkn : k < n), ∃ d' c : ℝ, 0 ≤ d' ∧ 0 ≤ c ∧
    ∀ x : (twoBlock n k hk hkn).Levi F,
      (NNReal.sqrt (LocalFieldData.leviModulus (LocalFieldData.ofInstances F)
          (twoBlock n k hk hkn) x : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ v : (twoBlock n k hk hkn).unipotentSubgroup F,
          ENNReal.ofReal (glXi F n ((twoBlock n k hk hkn).leviEmbedding F x * v) *
            (1 + matrixHeight F n ((twoBlock n k hk hkn).leviEmbedding F x * v)) ^ (-d'))
          ∂orbitalDescentRadicalHaar (E := F) (twoBlock n k hk hkn) ≤
        ENNReal.ofReal (c * (glXi F ((twoBlock n k hk hkn).size (0 : Fin 2)) (x (0 : Fin 2)) *
          glXi F ((twoBlock n k hk hkn).size (1 : Fin 2)) (x (1 : Fin 2))))

/-- **Conjugation integrals on all rational maximal tori**, by induction on `n` through the
two-block descent, from the elliptic case. -/
theorem glConjugationBound (hCT : GLTwoBlockConstantTerm F) :
    ∀ n, 0 < n → GLConjugationBound F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn T
  obtain ⟨g₀, hg₀, hT⟩ := T.property
  by_cases hell : IsRegularElliptic g₀
  · obtain ⟨d, C, hd, hC, hJ⟩ := exists_glConjIntegral_le_of_regularElliptic hn T hell hT
    refine ⟨d, C, 0, hd, hC, le_rfl, fun t ht hreg => ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact hJ t ht (T.weylDiscriminant_ne_zero ⟨⟨t, ht⟩, hreg⟩)
  obtain ⟨k, hk, hkn, g, T₀, T₁, hstr⟩ := exists_twoBlock_of_not_regularElliptic hn T hg₀ hT hell
  have hlt0 : (twoBlock n k hk hkn).size (0 : Fin 2) < n := hkn
  have hlt1 : (twoBlock n k hk hkn).size (1 : Fin 2) < n := by
    change n - k < n
    omega
  obtain ⟨d₀, C₀, e₀, hd₀, hC₀, he₀, hJ₀⟩ :=
    ih _ hlt0 ((twoBlock n k hk hkn).positive (0 : Fin 2)) T₀
  obtain ⟨d₁, C₁, e₁, hd₁, hC₁, he₁, hJ₁⟩ :=
    ih _ hlt1 ((twoBlock n k hk hkn).positive (1 : Fin 2)) T₁
  obtain ⟨d', c, hd', hc, hC⟩ := hCT n k hk hkn
  set d := 2 * max d₀ d₁ with hddef
  have hd : 0 ≤ d := by positivity
  set D := d + d' with hDdef
  have hD : 0 ≤ D := by positivity
  have hσg := matrixHeight_nonneg (F := F) g
  set a := (1 + matrixHeight F n g) ^ D with hadef
  set b := 1 + 2 * matrixHeight F n g with hbdef
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hb : 0 ≤ b := by linarith
  refine ⟨D, a * (2 ^ d' * c) * C₀ * C₁ * (b ^ d' * b ^ e₀ * b ^ e₁), d' + e₀ + e₁, hD,
    by positivity, by positivity, fun t ht hreg => ?_⟩
  obtain ⟨tM, rfl, h0, h1, hregM, hregi⟩ := hstr t ht hreg
  set L := (twoBlock n k hk hkn).leviEmbedding F tM with hLdef
  -- the discriminants
  have hDrel : relativeParabolicDiscriminant (twoBlock n k hk hkn) F tM ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero (twoBlock n k hk hkn) hregM
  have hD0 : weylDiscriminant (tM (0 : Fin 2)) ≠ 0 :=
    T₀.weylDiscriminant_ne_zero ⟨⟨tM (0 : Fin 2), h0⟩, hregi (0 : Fin 2)⟩
  have hD1 : weylDiscriminant (tM (1 : Fin 2)) ≠ 0 :=
    T₁.weylDiscriminant_ne_zero ⟨⟨tM (1 : Fin 2), h1⟩, hregi (1 : Fin 2)⟩
  have hprod : (∏ i, weylDiscriminant (tM i)) =
      weylDiscriminant (tM (0 : Fin 2)) * weylDiscriminant (tM (1 : Fin 2)) :=
    Fin.prod_univ_two (fun i => weylDiscriminant (tM i))
  have hDid : weylDiscriminant (g * L * g⁻¹) = weylDiscriminant (tM (0 : Fin 2)) *
      weylDiscriminant (tM (1 : Fin 2)) * relativeParabolicDiscriminant (twoBlock n k hk hkn) F tM := by
    rw [weylDiscriminant_conj, hLdef, weylDiscriminant_leviEmbedding _ tM hregi, hprod]
  set absF := LocalField.residueNormalizedAbsoluteValue F
  set r := Real.sqrt (absF (relativeParabolicDiscriminant (twoBlock n k hk hkn) F tM))
  set r₀ := Real.sqrt (absF (weylDiscriminant (tM (0 : Fin 2))))
  set r₁ := Real.sqrt (absF (weylDiscriminant (tM (1 : Fin 2))))
  have hsqrt : Real.sqrt (absF (weylDiscriminant (g * L * g⁻¹))) = r₀ * r₁ * r := by
    rw [hDid, map_mul, map_mul, Real.sqrt_mul (mul_nonneg (absF.nonneg _) (absF.nonneg _)),
      Real.sqrt_mul (absF.nonneg _)]
  -- the chain of integral bounds
  have hJ1 := glConjIntegral_conj_le hD g L
  have hJ2 := glConjIntegral_twoBlock_le hk hkn hd hd' hc hC tM hDrel
  have hJ3₀ : glConjIntegral F _ (d / 2) (tM (0 : Fin 2)) ≤
      ENNReal.ofReal (C₀ * (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ / r₀) :=
    (glConjIntegral_anti (by rw [hddef]; linarith [le_max_left d₀ d₁]) _).trans
      (hJ₀ _ h0 (hregi (0 : Fin 2)))
  have hJ3₁ : glConjIntegral F _ (d / 2) (tM (1 : Fin 2)) ≤
      ENNReal.ofReal (C₁ * (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ / r₁) :=
    (glConjIntegral_anti (by rw [hddef]; linarith [le_max_right d₀ d₁]) _).trans
      (hJ₁ _ h1 (hregi (1 : Fin 2)))
  have hs : (((NNReal.sqrt (residueAbsoluteNNReal F
      (relativeParabolicDiscriminant (twoBlock n k hk hkn) F tM)))⁻¹ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal r⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, Real.coe_sqrt]
    rfl
  -- heights
  set σt := matrixHeight F n (g * L * g⁻¹)
  have hσt := matrixHeight_nonneg (F := F) (g * L * g⁻¹)
  have hσL : matrixHeight F n L ≤ 2 * matrixHeight F n g + σt := by
    have := matrixHeight_conj_le g (g * L * g⁻¹)
    rwa [show g⁻¹ * (g * L * g⁻¹) * g = L by group] at this
  set u := b * (1 + σt)
  have hu (x : ℝ) (hx : 0 ≤ x) (hxL : x ≤ matrixHeight F n L) : 1 + x ≤ u := by
    simp only [u, hbdef]
    nlinarith
  have hσ0 := matrixHeight_le_leviEmbedding (twoBlock n k hk hkn) tM (0 : Fin 2)
  have hσ1 := matrixHeight_le_leviEmbedding (twoBlock n k hk hkn) tM (1 : Fin 2)
  have hσL0 := matrixHeight_nonneg (F := F) L
  have hw' : (1 + matrixHeight F n L) ^ d' ≤ u ^ d' :=
    Real.rpow_le_rpow (by linarith) (hu _ hσL0 le_rfl) hd'
  have hw0 : (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ ≤ u ^ e₀ :=
    Real.rpow_le_rpow (by linarith [matrixHeight_nonneg (F := F) (tM (0 : Fin 2))])
      (hu _ (matrixHeight_nonneg _) hσ0) he₀
  have hw1 : (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ ≤ u ^ e₁ :=
    Real.rpow_le_rpow (by linarith [matrixHeight_nonneg (F := F) (tM (1 : Fin 2))])
      (hu _ (matrixHeight_nonneg _) hσ1) he₁
  have hr : 0 ≤ r⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr₀ : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hp' : 0 ≤ (1 + matrixHeight F n L) ^ d' := Real.rpow_nonneg (by linarith) _
  have hp0 : 0 ≤ (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ :=
    Real.rpow_nonneg (by linarith [matrixHeight_nonneg (F := F) (tM (0 : Fin 2))]) _
  have hp1 : 0 ≤ (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ :=
    Real.rpow_nonneg (by linarith [matrixHeight_nonneg (F := F) (tM (1 : Fin 2))]) _
  have hX : 0 ≤ 2 ^ d' * (1 + matrixHeight F n L) ^ d' * c :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hp') hc
  have hY : glConjIntegral F _ (d / 2) (tM (0 : Fin 2)) *
        glConjIntegral F _ (d / 2) (tM (1 : Fin 2)) ≤
      ENNReal.ofReal (C₀ * (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ / r₀) *
        ENNReal.ofReal (C₁ * (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ / r₁) :=
    mul_le_mul' hJ3₀ hJ3₁
  have hstep : glConjIntegral F n D L ≤
      ENNReal.ofReal (2 ^ d' * (1 + matrixHeight F n L) ^ d' * c) * ENNReal.ofReal r⁻¹ *
        (ENNReal.ofReal (C₀ * (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ / r₀) *
          ENNReal.ofReal (C₁ * (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ / r₁)) := by
    rw [← hs]
    exact hJ2.trans (mul_le_mul' le_rfl hY)
  refine hJ1.trans ((mul_le_mul' le_rfl hstep).trans ?_)
  rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC₀ hp0) hr₀),
    ← ENNReal.ofReal_mul (mul_nonneg hX hr), ← ENNReal.ofReal_mul ha]
  apply ENNReal.ofReal_le_ofReal
  rw [hsqrt, Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
  have hmul (x : ℝ) : u ^ x = b ^ x * (1 + σt) ^ x := Real.mul_rpow hb (by linarith)
  have key : (1 + matrixHeight F n L) ^ d' * (1 + matrixHeight F _ (tM (0 : Fin 2))) ^ e₀ *
      (1 + matrixHeight F _ (tM (1 : Fin 2))) ^ e₁ ≤ u ^ d' * u ^ e₀ * u ^ e₁ :=
    mul_le_mul (mul_le_mul hw' hw0 hp0 (Real.rpow_nonneg (by positivity) _)) hw1 hp1
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  rw [hmul, hmul, hmul] at key
  exact induction_step_aux ha (Real.rpow_nonneg zero_le_two _) hc hC₀ hC₁ (Real.sqrt_nonneg _)
    hr₀ hr₁ key

end Induction

end Langlands.BaseChange
