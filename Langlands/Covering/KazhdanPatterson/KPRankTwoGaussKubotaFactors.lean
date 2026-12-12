import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalSections
import Langlands.Covering.KazhdanPatterson.KPLocalCellFactors

/-! # Triangular factors at a rank-two Kubota level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global
open KTheory (placeCompletion)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "F[" v "]" => placeCompletion K (Sum.inl v)
local notation "O[" v "]" => kpNumberFieldIntegralRings (K := K) (Sum.inl v)

/-- Lower, diagonal and upper coordinates of an element of a principal congruence
subgroup of `GL₂`. The root coordinates and the diagonal increments lie in `I`. -/
structure KPRankTwoPrincipalFactors (v : FinitePlace K) (I : Ideal (O[v]))
    (g : GeneralLinear 2 (F[v])) where
  lower : I
  diagonal : Fin 2 → (O[v])ˣ
  upper : I
  diagonal_sub_one_mem : ∀ i, (diagonal i : O[v]) - 1 ∈ I
  factorization : g =
    transvectionUnit fin2_zero_ne_one.symm ((lower : O[v]) : F[v]) *
      diagonalMatrixUnits _ (fun i => Units.map (O[v]).subtype.toMonoidHom (diagonal i)) *
      transvectionUnit fin2_zero_ne_one ((upper : O[v]) : F[v])

/-- Eliminate the lower left entry using the leading principal unit. The
second diagonal coordinate is the resulting Schur complement. -/
def rankTwoPrincipalFactors {v : FinitePlace K} {I : Ideal (O[v])}
    (hunit : ∀ z ∈ I, IsUnit (1 + z))
    (g : GeneralLinear 2 (F[v])) (hg : g ∈ kpRankTwoWhittakerPrincipalCongruence v I) :
    KPRankTwoPrincipalFactors v I g := by
  classical
  have hentries := principalCongruence_entries hg
  let G := hentries.choose
  obtain ⟨hG, hI⟩ := hentries.choose_spec
  have h00 : G 0 0 - 1 ∈ I := by simpa only [Matrix.one_apply_eq] using hI 0 0
  have h01 : G 0 1 ∈ I := by simpa using hI 0 1
  have h10 : G 1 0 ∈ I := by simpa using hI 1 0
  have h11 : G 1 1 - 1 ∈ I := by simpa only [Matrix.one_apply_eq] using hI 1 1
  have ha : IsUnit (G 0 0) := by simpa using hunit _ h00
  let a := ha.unit
  let x : O[v] := (a⁻¹ : (O[v])ˣ) * G 1 0
  let y : O[v] := (a⁻¹ : (O[v])ˣ) * G 0 1
  let d : O[v] := G 1 1 - G 1 0 * y
  have hx : x ∈ I := Ideal.mul_mem_left _ _ h10
  have hy : y ∈ I := Ideal.mul_mem_left _ _ h01
  have hd : d - 1 ∈ I := by
    rw [show d - 1 = (G 1 1 - 1) - G 1 0 * y by dsimp [d]; ring]
    exact Ideal.sub_mem _ h11 (Ideal.mul_mem_left _ _ hy)
  have hb : IsUnit d := by simpa using hunit _ hd
  let b := hb.unit
  let t : Fin 2 → (O[v])ˣ := ![a, b]
  have hxa : x * (a : O[v]) = G 1 0 := by
    rw [show x * (a : O[v]) = (↑(a⁻¹ * a) : O[v]) * G 1 0 by
      simp only [x, Units.val_mul]; ring, inv_mul_cancel, Units.val_one, one_mul]
  have hay : (a : O[v]) * y = G 0 1 := by simp [y, ← mul_assoc, ← Units.val_mul]
  have hxyb : G 1 1 = x * (a : O[v]) * y + (b : O[v]) := by
    change G 1 1 = x * (a : O[v]) * y + (hb.unit : O[v])
    rw [hxa, hb.unit_spec]
    dsimp [d]
    ring
  refine ⟨⟨x, hx⟩, t, ⟨y, hy⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [t, a, IsUnit.unit_spec] using h00
    · simpa [t, b, IsUnit.unit_spec] using hd
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_lower, coe_diag, coe_upper,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    rw [hG]
    change (G i j : F[v]) = _
    fin_cases i <;> fin_cases j
    · simp [t, a, Matrix.cons_val']
    · simpa [t, Matrix.cons_val'] using congrArg (fun z : O[v] => (z : F[v])) hay.symm
    · simpa [t, Matrix.cons_val'] using congrArg (fun z : O[v] => (z : F[v])) hxa.symm
    · simpa [t, Matrix.cons_val'] using congrArg (fun z : O[v] => (z : F[v])) hxyb

variable {n : ℕ} [NeZero n] {S : Finset (FinitePlace K)}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (L : KPRankTwoWhittakerLevels D S)

local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D (Sum.inl v))
local notation "q[" v "]" => projection (D.localCocycle (Sum.inl v))

omit [NeZero n] in
private theorem splitAt_eq_of_projection_eq (v : {v : FinitePlace K // v ∈ S})
    {a b : E[v.val]} (ha : a ∈ (L.splitAt v).range) (hb : b ∈ (L.splitAt v).range)
    (h : q[v.val] a = q[v.val] b) : a = b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [L.projection_splitAt, L.projection_splitAt] at h
  exact congrArg (L.splitAt v) (Subtype.ext h)

omit [NeZero n] in
private theorem weyl_square_mem_center (v : FinitePlace K) (w : E[v])
    (hw : q[v] w = GeneralLinear.permutation 2 (F[v]) Fin.revPerm) :
    w ^ 2 ∈ Subgroup.center E[v] := by
  have h : q[v] (w ^ 2) = 1 := by rw [map_pow, hw, pow_two, weyl_mul_weyl]
  exact (D.localCocycle (.inl v)).ker_projection_le_center h

private theorem conj_conj_of_sq_mem_center {G : Type*} [Group G] {a : G} (b : G)
    (h : a ^ 2 ∈ Subgroup.center G) : MulAut.conj a (MulAut.conj a b) = b := by
  change a * (a * b * a⁻¹) * a⁻¹ = b
  calc
    _ = a ^ 2 * b * (a ^ 2)⁻¹ := by rw [pow_two]; group
    _ = b := by
      rw [← Subgroup.mem_center_iff.mp h b, mul_inv_cancel_right]

/-- The reversing Weyl lift normalizes the Kubota splitting of a principal
congruence level whose diagonal principal units have `n`-th roots. -/
theorem kubota_conj_weyl_mem
    (upper : ∀ v : FinitePlace K, Multiplicative (F[v]) →* E[v])
    (weyl : ∀ v : FinitePlace K, E[v])
    (hu : ∀ v x, q[v] (upper v x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (hw : ∀ v, q[v] (weyl v) = GeneralLinear.permutation 2 (F[v]) Fin.revPerm)
    (hKubota : IsKPRankTwoKubotaLevel D L upper weyl)
    (v : {v : FinitePlace K // v ∈ S})
    (hunit : ∀ z ∈ L.idealAt v, IsUnit (1 + z))
    (hpow : ∀ z ∈ L.idealAt v, ∃ a : F[v.val], a ^ n = 1 + (z : F[v.val]))
    {k : E[v.val]} (hk : k ∈ (L.splitAt v).range) :
    weyl v.val * k * (weyl v.val)⁻¹ ∈ (L.splitAt v).range := by
  classical
  have hg : q[v.val] k ∈ kpRankTwoWhittakerPrincipalCongruence v.val (L.idealAt v) := by
    obtain ⟨g, rfl⟩ := hk
    rw [L.projection_splitAt]
    exact g.property
  let c := rankTwoPrincipalFactors hunit (q[v.val] k) hg
  let t : Fin 2 → (F[v.val])ˣ :=
    fun i => Units.map (O[v.val]).subtype.toMonoidHom (c.diagonal i)
  let z (i : Fin 2) : O[v.val] := (c.diagonal i : O[v.val]) - 1
  have hz (i : Fin 2) : z i ∈ L.idealAt v := c.diagonal_sub_one_mem i
  have htz (i : Fin 2) : (t i : F[v.val]) = 1 + (z i : F[v.val]) := by
    change (↑(c.diagonal i : O[v.val]) : F[v.val]) = _
    rw [← Subring.coe_one, ← Subring.coe_add, show 1 + z i = (c.diagonal i : O[v.val]) by
      dsimp [z]; ring]
  have hroots (i : Fin 2) : ∃ a : (F[v.val])ˣ, a ^ n = t i := by
    obtain ⟨a, ha⟩ := hpow (z i) (hz i)
    rw [← htz] at ha
    have hne : a ≠ 0 := by
      rintro rfl
      exact (Units.ne_zero (t i)) (by simpa only [zero_pow (NeZero.ne n)] using ha.symm)
    exact ⟨Units.mk0 a hne, Units.ext ha⟩
  choose α hα using hroots
  have hαz (i : Fin 2) : (α i : F[v.val]) ^ n = 1 + (z i : F[v.val]) :=
    (congrArg Units.val (hα i)).trans (htz i)
  let m (i : Fin 2) : E[v.val] :=
    sectionMap _ (diagonalMatrixUnits _ (Pi.mulSingle i (α i)))
  have hm (i : Fin 2) :
      q[v.val] (m i) = diagonalMatrixUnits _ (Pi.mulSingle i (α i)) := rfl
  have hd : m 0 ^ n * m 1 ^ n ∈ (L.splitAt v).range :=
    (hKubota v).2 (α 0) (α 1) (z 0) (z 1) (hz 0) (hz 1) (hαz 0) (hαz 1)
      (m 0) (m 1) (hm 0) (hm 1)
  have hπd : q[v.val] (m 0 ^ n * m 1 ^ n) = diagonalMatrixUnits _ t := by
    rw [map_mul, map_pow, map_pow, hm, hm, ← map_pow (diagonalMatrixUnits _),
      ← map_pow (diagonalMatrixUnits _), ← map_mul]
    congr 1
    funext i
    fin_cases i <;> simp [hα]
  let x := Multiplicative.ofAdd (↑(c.lower : O[v.val]) : F[v.val])
  let y := Multiplicative.ofAdd (↑(c.upper : O[v.val]) : F[v.val])
  let l := lowerLift (D.localCocycle (.inl v.val)) (upper v.val) (weyl v.val) x
  have hl : l ∈ (L.splitAt v).range :=
    ((hKubota v).1 c.lower c.lower.property).2
  have hr : upper v.val y ∈ (L.splitAt v).range :=
    ((hKubota v).1 c.upper c.upper.property).1
  have hkfactor : k = l * (m 0 ^ n * m 1 ^ n) * upper v.val y := by
    apply splitAt_eq_of_projection_eq D L v hk (mul_mem (mul_mem hl hd) hr)
    rw [map_mul, map_mul, hπd, hu, projection_lowerLift _ _ (hu v.val) _ (hw v.val)]
    exact c.factorization
  let W := MulAut.conj (weyl v.val)
  have hWl : W l ∈ (L.splitAt v).range := by
    have he : W l = upper v.val x :=
      conj_conj_of_sq_mem_center _ (weyl_square_mem_center D v.val (weyl v.val) (hw v.val))
    rw [he]
    exact ((hKubota v).1 c.lower c.lower.property).1
  have hWr : W (upper v.val y) ∈ (L.splitAt v).range :=
    ((hKubota v).1 c.upper c.upper.property).2
  have hmW (i : Fin 2) :
      q[v.val] (W (m i)) = diagonalMatrixUnits _ (Pi.mulSingle (Fin.revPerm i) (α i)) := by
    change q[v.val] (weyl v.val * m i * (weyl v.val)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hw, hm, weyl_conj_diag]
    congr 1
    funext j
    fin_cases i <;> fin_cases j <;> simp [Fin.revPerm_apply]
  have hswap : W (m 1) ^ n * W (m 0) ^ n ∈ (L.splitAt v).range :=
    (hKubota v).2 (α 1) (α 0) (z 1) (z 0) (hz 1) (hz 0) (hαz 1) (hαz 0)
      (W (m 1)) (W (m 0)) (hmW 1) (hmW 0)
  have htor (i : Fin 2) : W (m i) ∈ kpLocalTorusPreimage D (.inl v.val) :=
    ⟨_, (hmW i).symm⟩
  have hWd : W (m 0 ^ n * m 1 ^ n) ∈ (L.splitAt v).range := by
    rw [map_mul, map_pow, map_pow, kpLocalTorusPreimage_pow_commute D _ coefficient_pow
      (htor 0) (pow_mem (htor 1) n)]
    exact hswap
  change W k ∈ (L.splitAt v).range
  rw [hkfactor, map_mul, map_mul]
  exact mul_mem (mul_mem hWl hWd) hWr

/-- Conjugation by the inverse Weyl lift preserves the same Kubota level. -/
theorem kubota_conj_weyl_inv_mem
    (upper : ∀ v : FinitePlace K, Multiplicative (F[v]) →* E[v])
    (weyl : ∀ v : FinitePlace K, E[v])
    (hu : ∀ v x, q[v] (upper v x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (hw : ∀ v, q[v] (weyl v) = GeneralLinear.permutation 2 (F[v]) Fin.revPerm)
    (hKubota : IsKPRankTwoKubotaLevel D L upper weyl)
    (v : {v : FinitePlace K // v ∈ S})
    (hunit : ∀ z ∈ L.idealAt v, IsUnit (1 + z))
    (hpow : ∀ z ∈ L.idealAt v, ∃ a : F[v.val], a ^ n = 1 + (z : F[v.val]))
    {k : E[v.val]} (hk : k ∈ (L.splitAt v).range) :
    (weyl v.val)⁻¹ * k * weyl v.val ∈ (L.splitAt v).range := by
  let W := MulAut.conj (weyl v.val)
  have he : W.symm k = W k := by
    apply W.injective
    rw [MulEquiv.apply_symm_apply]
    exact (conj_conj_of_sq_mem_center k
      (weyl_square_mem_center D v.val (weyl v.val) (hw v.val))).symm
  change W.symm k ∈ (L.splitAt v).range
  rw [he]
  exact kubota_conj_weyl_mem D L upper weyl hu hw hKubota v hunit hpow hk

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
