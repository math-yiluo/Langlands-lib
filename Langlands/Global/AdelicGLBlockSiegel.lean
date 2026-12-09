import Langlands.Global.AdelicGLBorelBandCover
import Langlands.Global.AdelicGLRationalIwasawaBounds
import Langlands.Global.PositiveRealTorusLog
import Langlands.Global.AdelicSiegelDiagonalHeightBound
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-! # Siegel representatives for standard block parabolics -/

noncomputable section

universe u

open NumberField Set
open Langlands.GeneralLinear Langlands.Global.AdelicBlockDeterminantCharacter
open scoped NNReal Pointwise

namespace Langlands.Global.PrimitiveAdelicHeight

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

/-- The diagonal of positive archimedean ideles in real logarithmic coordinates. -/
def positiveDiagonal : Multiplicative (Fin r → ℝ) →ₜ* AdelicGL F r where
  toFun x := (borelDiagonal F r (fun i => PositiveRealIdeles.full F
    (PositiveRealTorus.expUnit (x.toAdd i)))).val
  map_one' := by
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F)
      (fun _ : Fin r => PositiveRealIdeles.full F (PositiveRealTorus.expUnit 0)) = 1
    have h : PositiveRealTorus.expUnit 0 = 1 := by
      apply Units.ext
      apply NNReal.eq
      exact Real.exp_zero
    simp only [h, map_one]
    exact map_one (GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin r) (Adeles F))
  map_mul' x y := by
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F)
      (fun i => PositiveRealIdeles.full F (PositiveRealTorus.expUnit (x.toAdd i + y.toAdd i))) = _
    rw [show (borelDiagonal F r (fun i => PositiveRealIdeles.full F
      (PositiveRealTorus.expUnit (x.toAdd i)))).val =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F)
          (fun i => PositiveRealIdeles.full F (PositiveRealTorus.expUnit (x.toAdd i))) from rfl]
    change _ = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F)
      (fun i => PositiveRealIdeles.full F (PositiveRealTorus.expUnit (x.toAdd i))) *
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F)
        (fun i => PositiveRealIdeles.full F (PositiveRealTorus.expUnit (y.toAdd i)))
    rw [← map_mul]
    congr 1
    funext i
    rw [Pi.mul_apply, ← map_mul]
    congr 1
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_add _ _
  continuous_toFun := continuous_subtype_val.comp ((continuous_borelDiagonal F r).comp
    (continuous_pi fun i => (PositiveRealIdeles.full F).continuous.comp
      (PositiveRealTorus.continuous_expUnit.comp (continuous_apply i))))

variable {r}

/-- The logarithmic Siegel chamber comparing adjacent coordinates within each block. -/
def blockSiegelChamber (P : BlockShape r) (t : ℝ) : Set (Fin r → ℝ) :=
  {x | ∀ (i : Fin P.length) (j k : Fin (P.size i)), j.val + 1 = k.val →
    x (P.index i k) ≤ x (P.index i j) + t}

local notation "B" => upperTriangularSubgroup r (Adeles F)

private theorem isUpperTriangular_leviProjection (P : BlockShape r) (g : P.parabolic (Adeles F))
    (hg : g.val.val.IsUpperTriangular) (i : Fin P.length) :
    (P.leviProjection (Adeles F) g i).val.IsUpperTriangular := by
  intro j k hkj
  exact hg (Geometric.index_strictMono P i hkj)

private theorem isUpperTriangular_of_leviProjection (P : BlockShape r)
    (g : P.parabolic (Adeles F))
    (hg : ∀ i, (P.leviProjection (Adeles F) g i).val.IsUpperTriangular) :
    g.val.val.IsUpperTriangular := by
  intro j k hkj
  obtain ⟨⟨i, a⟩, rfl⟩ := P.indexEquiv.surjective j
  obtain ⟨⟨l, b⟩, rfl⟩ := P.indexEquiv.surjective k
  change P.index l b < P.index i a at hkj
  rcases lt_trichotomy l i with hl | heq | hi
  · exact (P.mem_parabolic_iff _ _).mp g.property i l a b hl
  · subst l
    exact hg i ((Geometric.index_strictMono P i).lt_iff_lt.mp hkj)
  · exact ((P.index_lt_index_of_block_lt hi a b).not_gt hkj).elim

private theorem determinantNorm_eq_prod_upperTriangularNorm (n : ℕ)
    (b : upperTriangularSubgroup n (Adeles F)) :
    determinantNorm F n b.val = ∏ j, upperTriangularNorm F n j b := by
  rw [← prod_iwasawaNorm]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [Subgroup.coe_one, mul_one] using
    iwasawaNorm_borel_mul_compact F n j b (1 : standardCompact F n)

private theorem upperTriangularNorm_leviProjection (P : BlockShape r)
    (b : P.parabolic (Adeles F)) (hb : b.val.val.IsUpperTriangular)
    (i : Fin P.length) (j : Fin (P.size i)) :
    upperTriangularNorm F (P.size i) j
      ⟨P.leviProjection (Adeles F) b i, isUpperTriangular_leviProjection F P b hb i⟩ =
      upperTriangularNorm F r (P.index i j) ⟨b.val, hb⟩ := by
  apply congrArg (IdeleAbsoluteValue.full F)
  apply Units.ext
  rfl

/-- A rational parabolic translate has compact outer factors and a positive diagonal
in a fixed block Siegel chamber. The block sums of its diagonal logarithms give the
original sums of Iwasawa logarithms after multiplication by the field degree. -/
theorem exists_rational_parabolic_blockSiegel (P : BlockShape r) :
    ∃ (L R : Set (AdelicGL F r)) (t : ℝ), IsCompact L ∧ IsCompact R ∧
      L ⊆ (B : Set (AdelicGL F r)) ∧ 0 ≤ t ∧
      ∀ g : AdelicGL F r, ∃ (δ : P.parabolic F) (l k : AdelicGL F r) (x : Fin r → ℝ),
        l ∈ L ∧ k ∈ R ∧ x ∈ blockSiegelChamber P t ∧
        AdelicGL.rational F r δ.val * g = l * positiveDiagonal F r (Multiplicative.ofAdd x) * k ∧
        ∀ i, (Module.finrank ℚ F : ℝ) * (∑ j, x (P.index i j)) =
          ∑ j : Fin (P.size i), iwasawaLog F r g (P.index i j) := by
  classical
  choose Ω C c hΩ hΩ' hC hC' hc hred using fun i : Fin P.length =>
    exists_rational_mul_mem_siegelSetGL F (P.size i)
  obtain ⟨L, hL, hLrep⟩ := exists_isCompact_borelBandCover F r 1 1 zero_lt_one
  let S : Set (P.Levi (Adeles F)) := Set.pi Set.univ fun i =>
    (standardCompact F (P.size i) : Set (AdelicGL F (P.size i)))
  have hS : IsCompact S := isCompact_univ_pi fun i => isCompact_standardCompact F (P.size i)
  let d : ℝ := Module.finrank ℚ F
  have hd : 0 < d := by
    change 0 < (Module.finrank ℚ F : ℝ)
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  let t := ∑ i, |Real.log (c i)| / d
  refine ⟨Subtype.val '' L, P.leviEmbedding (Adeles F) '' S * (standardCompact F r : Set _),
    t, hL.image continuous_subtype_val, (hS.image (P.leviEmbeddingContinuous (Adeles F)).continuous).mul
      (isCompact_standardCompact F r), (fun _ ⟨l, _, hl⟩ => hl ▸ l.property),
    Finset.sum_nonneg (fun _ _ => div_nonneg (abs_nonneg _) hd.le), ?_⟩
  intro g
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization F r g
  let b₀ : B := ⟨b, hb⟩
  let bP : P.parabolic (Adeles F) := ⟨b, P.mem_parabolic_of_isUpperTriangular b hb⟩
  let m := P.leviProjection (Adeles F) bP
  choose γ N ω s κ heq hN hω hκ hineq using fun i => hred i (m i)
  let q := P.leviInParabolic F γ
  let κP := P.leviInParabolic (Adeles F) κ
  let b' := AdelicBlockParabolic.rational F P q * bP * κP⁻¹
  have hb' (i : Fin P.length) :
      (P.leviProjection (Adeles F) b' i).val = (N i) *
        Matrix.diagonal (fun j => (ω i j).val) *
        Matrix.diagonal (fun j => (PositiveRealIdeles.full F (s i j)).val) := by
    have h := heq i
    change ((AdelicGL.rational F (P.size i) (γ i) * m i) : AdelicGL F (P.size i)).val = _ at h
    simp only [b', map_mul, map_inv, leviProjection_rational, P.leviProjection_section,
      κP, q, Pi.mul_apply, Pi.inv_apply]
    change ((AdelicGL.rational F (P.size i) (γ i) * m i).val : Matrix _ _ _) * (κ i)⁻¹.val = _
    rw [h, Matrix.mul_assoc (_ * _), ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hN' (i : Fin P.length) := hΩ' i (N i) (hN i)
  have hb'up (i : Fin P.length) : (P.leviProjection (Adeles F) b' i).val.IsUpperTriangular := by
    rw [hb' i]
    exact ((hN' i).1.mul (Matrix.blockTriangular_diagonal _)).mul (Matrix.blockTriangular_diagonal _)
  let b₁ : B := ⟨b'.val, isUpperTriangular_of_leviProjection F P b' hb'up⟩
  let x (j : Fin r) := Real.log ((s (P.indexEquiv.symm j).1 (P.indexEquiv.symm j).2 : ℝ≥0) : ℝ)
  have hx (i : Fin P.length) (j : Fin (P.size i)) : x (P.index i j) =
      Real.log ((s i j : ℝ≥0) : ℝ) := by
    change Real.log ((s (P.indexEquiv.symm (P.indexEquiv ⟨i, j⟩)).1
      (P.indexEquiv.symm (P.indexEquiv ⟨i, j⟩)).2 : ℝ≥0) : ℝ) = _
    rw [Equiv.symm_apply_apply]
  have hdiag (i : Fin P.length) (j : Fin (P.size i)) :
      upperTriangularDiagonal F r b₁ (P.index i j) = ω i j * PositiveRealIdeles.full F (s i j) := by
    apply Units.ext
    change (P.leviProjection (Adeles F) b' i).val j j = _
    rw [hb' i, diag_mul_of_isUpperTriangular ((hN' i).1.mul (Matrix.blockTriangular_diagonal _))
      (Matrix.blockTriangular_diagonal _) j,
      diag_mul_of_isUpperTriangular (hN' i).1 (Matrix.blockTriangular_diagonal _) j,
      (hN' i).2 j, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, one_mul]
    rfl
  let a : B := borelDiagonal F r (fun j => PositiveRealIdeles.full F (PositiveRealTorus.expUnit (x j)))
  have hab (i : Fin P.length) (j : Fin (P.size i)) :
      upperTriangularDiagonal F r a (P.index i j) = PositiveRealIdeles.full F (s i j) := by
    rw [show upperTriangularDiagonal F r a (P.index i j) =
      PositiveRealIdeles.full F (PositiveRealTorus.expUnit (x (P.index i j))) from
        upperTriangularDiagonal_borelDiagonal F r _ _, hx, PositiveRealTorus.expUnit_log]
  have hnormω (i : Fin P.length) (j : Fin (P.size i)) :
      IdeleAbsoluteValue.full F (ω i j) = 1 := hC' i (hω i j)
  have hunit (k : Fin r) : upperTriangularNorm F r k (b₁ * a⁻¹) = 1 := by
    obtain ⟨⟨i, j⟩, rfl⟩ := P.indexEquiv.surjective k
    change IdeleAbsoluteValue.full F (upperTriangularDiagonal F r (b₁ * a⁻¹) (P.index i j)) = 1
    rw [upperTriangularDiagonal_mul, hdiag]
    have hinv : upperTriangularDiagonal F r a⁻¹ (P.index i j) =
        (upperTriangularDiagonal F r a (P.index i j))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← upperTriangularDiagonal_mul, inv_mul_cancel]
      apply Units.ext
      exact Matrix.one_apply_eq _
    rw [hinv, hab, mul_inv_cancel_right, hnormω]
  obtain ⟨η, hη⟩ := hLrep (b₁ * a⁻¹) (fun j => by rw [hunit j]; exact ⟨le_rfl, le_rfl⟩)
  let ηP : P.parabolic F := ⟨η.val, P.mem_parabolic_of_isUpperTriangular η.val η.property⟩
  let l := rationalUpperTriangular F r η * (b₁ * a⁻¹)
  let k₁ := κP.val * k
  have hκS : κ ∈ S := fun i _ => hκ i
  refine ⟨ηP * q, l.val, k₁, x, ⟨l, hη, rfl⟩,
    Set.mul_mem_mul ⟨κ, hκS, rfl⟩ hk, ?_, ?_, ?_⟩
  · intro i j k' hjk
    rw [hx, hx]
    have hh := hineq i j k' hjk
    simp only [PositiveRealIdeles.absoluteValue_full, Units.val_pow_eq_pow_val, NNReal.coe_pow] at hh
    have hj : 0 < ((s i j : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (s i j).ne_zero)
    have hk' : 0 < ((s i k' : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (s i k').ne_zero)
    have hlog := Real.strictMonoOn_log.monotoneOn (pow_pos hk' _) (mul_pos (hc i) (pow_pos hj _)) hh
    rw [Real.log_mul (hc i).ne' (pow_pos hj _).ne', Real.log_pow, Real.log_pow] at hlog
    have ht : Real.log (c i) / d ≤ t := (div_le_div_of_nonneg_right (le_abs_self _) hd.le).trans
      (Finset.single_le_sum (f := fun i => |Real.log (c i)| / d)
        (fun _ _ => div_nonneg (abs_nonneg _) hd.le) (Finset.mem_univ _))
    have hlog' : Real.log ((s i k' : ℝ≥0) : ℝ) ≤ Real.log ((s i j : ℝ≥0) : ℝ) + Real.log (c i) / d := by
      apply le_of_mul_le_mul_left _ hd
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
      simpa only [d, add_comm] using hlog
    exact hlog'.trans (add_le_add_right ht _)
  · rw [hg]
    change AdelicGL.rational F r (η.val * q.val) * (b * k) =
      (AdelicGL.rational F r η.val * (b'.val * a.val⁻¹)) * a.val * (κP.val * k)
    rw [map_mul]
    change _ = (AdelicGL.rational F r η.val *
      ((AdelicGL.rational F r q.val * b * κP.val⁻¹) * a.val⁻¹)) * a.val * (κP.val * k)
    group
  · intro i
    let bᵢ : upperTriangularSubgroup (P.size i) (Adeles F) :=
      ⟨m i, isUpperTriangular_leviProjection F P bP hb i⟩
    let b₁ᵢ : upperTriangularSubgroup (P.size i) (Adeles F) :=
      ⟨P.leviProjection (Adeles F) b' i, hb'up i⟩
    have hdet : determinantNorm F (P.size i) b₁ᵢ.val = determinantNorm F (P.size i) bᵢ.val := by
      have h := Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact
        (determinantNorm F (P.size i)).toMonoidHom (determinantNorm F (P.size i)).continuous
        (standardCompact F (P.size i)) (isCompact_standardCompact F (P.size i)) (hκ i)
      change determinantNorm F (P.size i) (κ i) = 1 at h
      simp only [b₁ᵢ, bᵢ, b', m, map_mul, map_inv, leviProjection_rational,
        P.leviProjection_section, Pi.mul_apply, Pi.inv_apply, q, κP, rationalLevi,
        MonoidHom.coe_mk, OneHom.coe_mk, determinantNorm_rational, h, one_mul, inv_one, mul_one]
    have hprod : (∏ j, upperTriangularNorm F r (P.index i j) b₁) =
        ∏ j, upperTriangularNorm F r (P.index i j) b₀ := by
      rw [determinantNorm_eq_prod_upperTriangularNorm F _ b₁ᵢ,
        determinantNorm_eq_prod_upperTriangularNorm F _ bᵢ] at hdet
      calc
        _ = ∏ j, upperTriangularNorm F (P.size i) j b₁ᵢ := Finset.prod_congr rfl fun j _ =>
          (upperTriangularNorm_leviProjection F P b' b₁.property i j).symm
        _ = ∏ j, upperTriangularNorm F (P.size i) j bᵢ := hdet
        _ = _ := Finset.prod_congr rfl fun j _ =>
          upperTriangularNorm_leviProjection F P bP hb i j
    have hnorm (j : Fin (P.size i)) :
        upperTriangularNorm F r (P.index i j) b₁ = s i j ^ Module.finrank ℚ F := by
      change IdeleAbsoluteValue.full F (upperTriangularDiagonal F r b₁ _) = _
      rw [hdiag, map_mul, hnormω, one_mul, PositiveRealIdeles.absoluteValue_full]
    have hlog := congrArg (fun z : ℝ≥0ˣ => Real.log ((z : ℝ≥0) : ℝ)) hprod
    simp only [Units.coe_prod, NNReal.coe_prod] at hlog
    rw [Real.log_prod (fun j _ => (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (upperTriangularNorm F r (P.index i j) b₁).ne_zero)).ne'),
      Real.log_prod (fun j _ => (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (upperTriangularNorm F r (P.index i j) b₀).ne_zero)).ne')] at hlog
    simp only [hnorm, Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow, ← Finset.mul_sum] at hlog
    have hIwa (j : Fin r) :
        iwasawaNorm F r j g = upperTriangularNorm F r j b₀ := by
      rw [hg]
      exact iwasawaNorm_borel_mul_compact F r j b₀ ⟨k, hk⟩
    simpa only [hx, iwasawaLog, hIwa] using hlog

end Langlands.Global.PrimitiveAdelicHeight
