import Langlands.BaseChange.Unitary.SimilitudeRadicalModulus
import Langlands.BaseChange.Unitary.SimilitudeTorusLattice
import Langlands.Group.GL.SingletonBlocks
import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation
import Langlands.BaseChange.Unitary.SimilitudeLeviDecomposition

/-! # The elementary trace density of the diagonal torus of a similitude group

See `SimilitudeElementaryDensity.md`.
-/

noncomputable section

set_option autoImplicit false

open scoped NNReal
open MeasureTheory
open Langlands.GeneralLinear (BlockShape)
open Langlands.GeneralLinear.BruhatNormalForm

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The standard Levi shape with singleton blocks in every factor. -/
def singletonShape : StandardLeviShape C.unitary where
  blocks _ := BlockShape.singletons n
  reverseBlocks _ := rfl

/-- The unitriangular radical of the similitude group is the standard radical of the singleton
shape. -/
theorem N_eq_standardRadical_singletonShape : C.N = C.standardRadical C.singletonShape := by
  ext g
  rw [C.mem_N_iff_toPi_mem_piUpper]
  change C.toPi g ∈ piUpper n C.unitary.B ↔
    C.toPi g ∈ Subgroup.pi Set.univ (fun w => (BlockShape.singletons n).unipotentSubgroup
      (C.unitary.B w))
  simp only [BlockShape.singletons_unipotentSubgroup]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

private local instance : Fintype C.unitary.W := Fintype.ofFinite _

/-- The square of the Haar modulus of conjugation by a diagonal similitude on a standard radical
is the product of the normalized absolute values of the ratios of its diagonal entries above the
block diagonal. -/
theorem closedRestrictCharacter_sq (P : StandardLeviShape C.unitary) (M : Subgroup C.G)
    (hMN : M ≤ Subgroup.normalizer (C.standardRadical P : Set C.G)) (hMT : M ≤ C.T) (t : M) :
    ((HaarModulus.closedRestrictCharacter (C.standardRadical P) (C.isClosed_standardRadical P)
        M hMN t : ℝ≥0ˣ) : ℝ) ^ 2 =
      ∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          C.diagEntryRatioAbs t ⟨w, i, j⟩ else 1 := by
  have ht : (t : C.G) ∈ C.T := hMT t.2
  have hN : (t : C.G) ∈ Subgroup.normalizer (C.standardRadical P : Set C.G) := hMN t.2
  let : LocallyCompactSpace (C.standardRadical P) :=
    (C.isClosed_standardRadical P).locallyCompactSpace
  let : MeasurableSpace (C.standardRadical P) := borel _
  have : BorelSpace (C.standardRadical P) := ⟨rfl⟩
  have hchar := C.mulEquivHaarChar_normalizerConj_eq_antiRadical P ht hN
  have hsq := C.addEquivAddHaarChar_radicalFiltrationConj P ht
  have hprod := C.addEquivAddHaarChar_radicalFiltrationConj_eq_prod P ht
  rw [← C.prod_radicalEntries_eq P ht]
  change ((mulEquivHaarChar (HaarModulus.normalizerConj (C.standardRadical P) ⟨t, hN⟩) : ℝ≥0) :
    ℝ) ^ 2 = _
  rw [hchar, ← NNReal.coe_pow, ← hsq, hprod, NNReal.coe_prod]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem singletonShape_coordinateBlock (w : C.unitary.W) (x : Fin n) :
    ((C.singletonShape.blocks w).coordinateBlock x : ℕ) = x := by
  change (((BlockShape.singletons n).indexEquiv.symm x).1 : ℕ) = x
  have h : (BlockShape.singletons n).indexEquiv.symm x = ⟨x, 0⟩ :=
    (Equiv.symm_apply_eq _).mpr (BlockShape.singletons_indexEquiv_apply x 0).symm
  rw [h]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The normalized absolute value of a ratio of diagonal entries of a diagonal similitude, in
terms of the diagonal orders. -/
theorem diagEntryRatioAbs_eq (t : C.T) (w : C.unitary.W) (i j : Fin n) :
    C.diagEntryRatioAbs t.val ⟨w, i, j⟩ =
      ((C.unitary.localData w).residueCardinality : ℝ) ^
        (-(C.diagonalOrd t w i - C.diagonalOrd t w j)) := by
  have hi := C.matrixUnit_apply_diag_ne_zero t.2 w i
  have hj := C.matrixUnit_apply_diag_ne_zero t.2 w j
  rw [diagEntryRatioAbs, LocalFieldData.normalizedAbs_of_ne_zero _ (div_ne_zero hi hj),
    div_eq_mul_inv, LocalFieldData.ord_mul _ hi (inv_ne_zero hj), LocalFieldData.ord_inv,
    C.diagonalOrd_eq_ord, C.diagonalOrd_eq_ord]
  rfl

end SimilitudeModel

section Counting

variable {ι κ Λ : Type*} [Fintype κ]

open Classical in
/-- Counting the weighted entries of positive roots. Each entry has its weight on exactly one
root or half-root ray; summing the entries with their degrees gives twice the weighted sum of
the roots. -/
theorem sum_degree_weight_eq (E : Finset ι) (deg : ι → ℕ) (weight : ι → Λ → ℤ)
    (root : κ → Λ → ℤ) (rd sB wm : κ → ℕ)
    (hex : ∀ e ∈ E, ∃ i, root i = weight e ∨ ∀ τ, root i τ = 2 * weight e τ)
    (hinj : Function.Injective root) (hnz : ∀ i, ∃ τ, root i τ ≠ 0)
    (h3 : ∀ i, ∀ e ∈ E, ¬ ∀ τ, weight e τ = 2 * root i τ)
    (hA : ∀ i, ∑ e ∈ E.filter (fun e => root i = weight e), deg e = 2 * rd i)
    (hB : ∀ i, ∑ e ∈ E.filter (fun e => ∀ τ, root i τ = 2 * weight e τ), deg e = sB i)
    (hrd : ∀ i, 0 < rd i) (hwm : ∀ i, (2 * wm i : ℝ) = 2 * rd i + sB i / 2) (τ : Λ) :
    ∑ e ∈ E, (deg e : ℝ) * weight e τ = ∑ i, 2 * (wm i : ℝ) * root i τ := by
  let A : κ → ι → Prop := fun i e => root i = weight e
  let Bp : κ → ι → Prop := fun i e => ∀ τ, root i τ = 2 * weight e τ
  -- no entry lies on a root ray and on a half-root ray at once
  have hAB (e : ι) (he : e ∈ E) (i j : κ) (hi : A i e) (hj : Bp j e) : False := by
    have hji : ∀ τ, root j τ = 2 * root i τ := fun τ => by rw [hj τ, hi]
    obtain ⟨e', he', hwe'⟩ : ∃ e' ∈ E, root j = weight e' := by
      by_contra hno
      have h0 : ∑ e ∈ E.filter (fun e => root j = weight e), deg e = 0 := by
        rw [Finset.filter_false_of_mem fun e he hw => hno ⟨e, he, hw⟩, Finset.sum_empty]
      have h1 := hA j
      have h2 := hrd j
      omega
    exact h3 i e' he' fun τ => by rw [← hwe', hji τ]
  have huniq (e : ι) (he : e ∈ E) :
      (Finset.univ.filter fun i => A i e ∨ Bp i e).card = 1 := by
    obtain ⟨i, hi⟩ := hex e he
    refine Finset.card_eq_one.mpr ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using hi,
      fun j hj => ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hinj (hj.trans hi.symm)
    · exact (hAB e he i j hi hj).elim
    · exact (hAB e he j i hj hi).elim
    · exact hinj (funext fun τ => (hj τ).trans (hi τ).symm)
  have hdisj (i : κ) (e : ι) : ¬ (A i e ∧ Bp i e) := by
    rintro ⟨hi, hj⟩
    obtain ⟨τ, hτ⟩ := hnz i
    have h1 := hj τ
    rw [show root i τ = weight e τ from congrFun hi τ] at h1
    apply hτ
    rw [show root i τ = weight e τ from congrFun hi τ]
    omega
  calc ∑ e ∈ E, (deg e : ℝ) * weight e τ
      = ∑ e ∈ E, ∑ i, (if A i e ∨ Bp i e then (deg e : ℝ) * weight e τ else 0) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, huniq e he,
          one_smul]
    _ = ∑ i, ∑ e ∈ E, (if A i e ∨ Bp i e then (deg e : ℝ) * weight e τ else 0) :=
        Finset.sum_comm
    _ = ∑ i, 2 * (wm i : ℝ) * root i τ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsplit : ∀ e, (if A i e ∨ Bp i e then (deg e : ℝ) * weight e τ else 0) =
            (if A i e then (deg e : ℝ) * root i τ else 0) +
              (if Bp i e then (deg e : ℝ) * (root i τ / 2) else 0) := by
          intro e
          by_cases ha : A i e
          · have hb : ¬ Bp i e := fun hb => hdisj i e ⟨ha, hb⟩
            simp only [ha, hb, true_or, ↓reduceIte, add_zero]
            rw [show root i τ = weight e τ from congrFun ha τ]
          · by_cases hb : Bp i e
            · simp only [ha, hb, or_true, ↓reduceIte, zero_add]
              rw [hb τ]
              push_cast
              ring
            · simp only [ha, hb, or_self, ↓reduceIte, add_zero]
        rw [Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Nat.cast_sum, ← Nat.cast_sum, hA i, hB i]
        have h := hwm i
        push_cast
        linear_combination (-(root i τ : ℝ)) * h

end Counting

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  [IsTopologicalRing S] [T2Space S] [NeZero n]

private local instance : Fintype C.unitary.W := Fintype.ofFinite _

theorem closedRestrictCharacter_sq_of_eq (N : Subgroup C.G) (hN : IsClosed (N : Set C.G))
    (P : StandardLeviShape C.unitary) (hNP : N = C.standardRadical P) (M : Subgroup C.G)
    (hMN : M ≤ Subgroup.normalizer (N : Set C.G)) (hMT : M ≤ C.T) (t : M) :
    ((HaarModulus.closedRestrictCharacter N hN M hMN t : ℝ≥0ˣ) : ℝ) ^ 2 =
      ∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          C.diagEntryRatioAbs t ⟨w, i, j⟩ else 1 := by
  subst hNP
  exact C.closedRestrictCharacter_sq P M hMN hMT t

/-- The diagonal orders of a torus element are those of the uniformizer value of its
valuation. -/
theorem diagonalOrd_atUniformizer (T : PrincipalSeries.TorusCoordinates C.principalSeriesBorel)
    (t : C.principalSeriesBorel.borel.M) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd t w i =
      C.diagonalOrd (T.atUniformizer (Multiplicative.toAdd (T.valuation t))) w i := by
  let s : C.principalSeriesBorel.borel.M := T.atUniformizer (Multiplicative.toAdd (T.valuation t))
  have hs : T.valuation s = T.valuation t := T.valuation_uniformizer _
  have hk : s⁻¹ * t ∈ C.principalSeriesBorel.torusLevel.subgroup := by
    rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
  have hK : ((s⁻¹ * t : C.T) : C.G) ∈ C.K.subgroup := hk
  have h0 := (C.mem_K_iff_diagonalOrd (s⁻¹ * t)).mp hK w i
  have h1 := C.diagonalOrd_mul_apply s (s⁻¹ * t) w i
  have h3 : C.diagonalOrd t w i = C.diagonalOrd (s * (s⁻¹ * t)) w i :=
    congrArg (fun x => C.diagonalOrd x w i) (mul_inv_cancel_left s t).symm
  rw [h0, add_zero] at h1
  exact h3.trans h1

/-- The elementary trace density times the half-modulus is the inverse square root of the
modulus. -/
theorem _root_.Langlands.ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Tr : Langlands.ClosedSemidirect.Triple G) (t : Tr.M) :
    Jacquet.elementaryTraceDensity Tr.U Tr.M Tr.closed_U Tr.normalizes t * (Tr.halfModulus t : ℂ) =
      (((NNReal.sqrt (HaarModulus.closedRestrictCharacter Tr.U Tr.closed_U Tr.M Tr.normalizes t :
        ℝ≥0)) : ℝ) : ℂ)⁻¹ := by
  set δ : ℝ≥0 := (HaarModulus.closedRestrictCharacter Tr.U Tr.closed_U Tr.M Tr.normalizes t :
    ℝ≥0) with hδdef
  have hδ : (0 : ℝ) < δ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [Jacquet.elementaryTraceDensity, Jacquet.complexCharacter_apply]
  change ((δ : ℝ) : ℂ)⁻¹ * ((NNReal.sqrt δ : ℝ) : ℂ) = ((NNReal.sqrt δ : ℝ) : ℂ)⁻¹
  have hs : (δ : ℝ) = (NNReal.sqrt δ : ℝ) * (NNReal.sqrt δ : ℝ) := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
  have hs0 : (NNReal.sqrt δ : ℝ) ≠ 0 := by
    rw [Real.coe_sqrt]; exact (Real.sqrt_pos.mpr hδ).ne'
  rw [hs]
  push_cast
  field_simp

open Classical in
/-- **The density identity.** For torus and root coordinates attached to the matrix entries,
the elementary trace density of a torus element times its half-modulus is
`q ^ ρ(τ)`, with `τ` the valuation of the element. -/
theorem elementaryTraceDensity_mul_halfModulus
    {T : PrincipalSeries.TorusCoordinates C.principalSeriesBorel}
    (R : PrincipalSeries.RootData T) (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (t : C.principalSeriesBorel.borel.M) :
    Jacquet.elementaryTraceDensity C.principalSeriesBorel.borel.U C.principalSeriesBorel.borel.M
        C.principalSeriesBorel.borel.closed_U C.principalSeriesBorel.borel.normalizes t *
      (C.principalSeriesBorel.borel.halfModulus t : ℂ) = PrincipalSeries.elementaryFactor R t := by
  obtain ⟨degree, hdeg, hex, h3, hsum⟩ := hR
  let δ : ℝ≥0 := ((HaarModulus.closedRestrictCharacter C.principalSeriesBorel.borel.U
    C.principalSeriesBorel.borel.closed_U C.principalSeriesBorel.borel.M
    C.principalSeriesBorel.borel.normalizes t : ℝ≥0ˣ) : ℝ≥0)
  let τ := Multiplicative.toAdd (T.valuation t)
  let o : C.unitary.W → Fin n → ℤ := fun w i => C.diagonalOrd t w i
  have hq : (0 : ℝ) < T.q := by exact_mod_cast lt_trans Nat.zero_lt_one T.one_lt_q
  -- the square of the modulus as a power of `q`
  have hsq : (δ : ℝ) ^ 2 = (T.q : ℝ) ^ (-(∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then ((degree w : ℝ) * ((o w i - o w j : ℤ) : ℝ)) else 0)) := by
    have h := C.closedRestrictCharacter_sq_of_eq C.N C.principalSeriesBorel.borel.closed_U
      C.singletonShape C.N_eq_standardRadical_singletonShape C.T
      C.principalSeriesBorel.borel.normalizes le_rfl t
    refine h.trans ?_
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [C.singletonShape_coordinateBlock, Fin.val_fin_lt]
    split_ifs with hij
    · rw [C.diagEntryRatioAbs_eq t w i j, hdeg w]
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    · simp
  -- the exponent is `4 ρ(τ)`
  have hexp : (∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then ((degree w : ℝ) * ((o w i - o w j : ℤ) : ℝ)) else 0) = 4 * R.rho τ := by
    let E := (Finset.univ : Finset (C.unitary.W × Fin n × Fin n)).filter (C.IsPositiveEntry none)
    have hcount := sum_degree_weight_eq E (fun e => degree e.1) (C.entryWeight T (MonoidHom.id C.T))
      (fun i => ⇑(R.root i)) (fun i => (R.kind i).residueDegree)
      (fun i => match R.kind i with | .reduced _ => 0 | .multipliable f => 4 * f)
      (fun i => (R.kind i).weightedMultiplicity)
      (fun e he => by
        obtain ⟨i, hi⟩ := hex e he
        exact ⟨i, hi.imp id fun ⟨_, _, h⟩ => h⟩)
      (fun a b hab => R.root_injective (DFunLike.coe_injective hab))
      (fun i => ⟨R.coroot i, by rw [R.coroot_pairing]; norm_num⟩)
      h3 (fun i => (hsum i).1) (fun i => (hsum i).2) R.positive_degree
      (fun i => by
        cases hk : R.kind i <;>
          simp only [PrincipalSeries.RankOneKind.weightedMultiplicity,
            PrincipalSeries.RankOneKind.residueDegree] <;> push_cast <;> ring) τ
    have hrho : 4 * R.rho τ = ∑ i, 2 * ((R.kind i).weightedMultiplicity : ℝ) * (R.root i τ : ℝ) := by
      unfold PrincipalSeries.RootData.rho
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrho, ← hcount]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hpos : C.IsPositiveEntry none (w, i, j) ↔ i < j := by
      simp [IsPositiveEntry]
    by_cases hij : i < j
    · simp only [hij, hpos.mpr hij, ↓reduceIte]
      simp only [entryWeight, o, C.diagonalOrd_atUniformizer T t]
      push_cast
      rfl
    · simp only [hij, show ¬ C.IsPositiveEntry none (w, i, j) from fun h => hij (hpos.mp h),
        ↓reduceIte]
  rw [hexp] at hsq
  -- conclude
  have hδ : (δ : ℝ) = (T.q : ℝ) ^ (-(2 * R.rho τ)) := by
    have h1 : ((T.q : ℝ) ^ (-(2 * R.rho τ))) ^ 2 = (T.q : ℝ) ^ (-(4 * R.rho τ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    rw [← h1] at hsq
    exact (pow_left_inj₀ δ.coe_nonneg (Real.rpow_nonneg hq.le _) two_ne_zero).mp hsq
  have hsqrt : (NNReal.sqrt δ : ℝ) = (T.q : ℝ) ^ (-R.rho τ) := by
    rw [Real.coe_sqrt, hδ, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [Jacquet.elementaryTraceDensity, Jacquet.complexCharacter_apply]
  change ((δ : ℝ) : ℂ)⁻¹ * ((NNReal.sqrt δ : ℝ) : ℂ) = (((T.q : ℝ) ^ R.rho τ : ℝ) : ℂ)
  rw [hsqrt, hδ, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg hq.le,
    ← Real.rpow_add hq]
  congr 2
  ring

theorem standardLevi_diagonalOrd_atUniformizer (P : StandardLeviShape C.unitary)
    (T : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel P))
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd (C.standardLeviTorusInclusion P t) w i =
      C.diagonalOrd (C.standardLeviTorusInclusion P
        (T.atUniformizer (Multiplicative.toAdd (T.valuation t)))) w i := by
  let s := T.atUniformizer (Multiplicative.toAdd (T.valuation t))
  have hs : T.valuation s = T.valuation t := T.valuation_uniformizer _
  have hk : s⁻¹ * t ∈ (C.standardLeviPrincipalSeriesBorel P).torusLevel.subgroup := by
    rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
  have hK : ((C.standardLeviTorusInclusion P (s⁻¹ * t) : C.T) : C.G) ∈ C.K.subgroup := hk
  have h0 := (C.mem_K_iff_diagonalOrd _).mp hK w i
  have h1 := C.diagonalOrd_mul_apply (C.standardLeviTorusInclusion P s)
    (C.standardLeviTorusInclusion P (s⁻¹ * t)) w i
  rw [← map_mul, h0, add_zero] at h1
  have h3 : C.diagonalOrd (C.standardLeviTorusInclusion P t) w i =
      C.diagonalOrd (C.standardLeviTorusInclusion P (s * (s⁻¹ * t))) w i :=
    congrArg (fun x => C.diagonalOrd (C.standardLeviTorusInclusion P x) w i)
      (mul_inv_cancel_left s t).symm
  exact h3.trans h1

/-- On the torus of a standard Levi subgroup, the square root of the modulus of the Levi
radical is that of the full radical divided by that of the standard radical. -/
theorem standardLevi_sqrt_closedRestrictCharacter (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) :
    ((NNReal.sqrt (HaarModulus.closedRestrictCharacter
        (C.standardLeviPrincipalSeriesBorel P).borel.U
        (C.standardLeviPrincipalSeriesBorel P).borel.closed_U
        (C.standardLeviPrincipalSeriesBorel P).borel.M
        (C.standardLeviPrincipalSeriesBorel P).borel.normalizes t : ℝ≥0) : ℝ) : ℂ) *
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter (C.standardRadical P)
        (C.isClosed_standardRadical P) C.T
        ((C.torus_le_standardLevi P).trans (C.standardLevi_le_normalizer P))
        (C.standardLeviTorusInclusion P t) : ℝ≥0) : ℝ) : ℂ) =
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter C.N C.principalSeriesBorel.borel.closed_U
        C.T C.principalSeriesBorel.borel.normalizes (C.standardLeviTorusInclusion P t) : ℝ≥0) :
        ℝ) : ℂ) := by
  have hratio := (C.radicalComplement P).halfModulusRatio_apply (C.isClosed_standardLevi P)
    (C.torus_le_standardLevi P)
    (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)) t
  have hv : ((C.principalSeriesBorel.borel.halfModulus (C.standardLeviTorusInclusion P t) : ℂˣ) :
      ℂ) * ((((C.standardLeviPrincipalSeriesBorel P).borel.halfModulus t)⁻¹ : ℂˣ) : ℂ) =
      ((HaarModulus.closedHalfCharacter (C.standardRadical P) (C.isClosed_standardRadical P)
        (C.standardLevi P) (C.standardLevi_le_normalizer P) t.val : ℂˣ) : ℂ) :=
    congrArg Units.val hratio
  rw [Units.val_inv_eq_inv_val] at hv
  change ((NNReal.sqrt (HaarModulus.closedRestrictCharacter C.N
      C.principalSeriesBorel.borel.closed_U C.T C.principalSeriesBorel.borel.normalizes
      (C.standardLeviTorusInclusion P t) : ℝ≥0) : ℝ) : ℂ) *
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter
        (C.standardLeviPrincipalSeriesBorel P).borel.U
        (C.standardLeviPrincipalSeriesBorel P).borel.closed_U
        (C.standardLeviPrincipalSeriesBorel P).borel.M
        (C.standardLeviPrincipalSeriesBorel P).borel.normalizes t : ℝ≥0) : ℝ) : ℂ)⁻¹ =
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter (C.standardRadical P)
        (C.isClosed_standardRadical P) C.T
        ((C.torus_le_standardLevi P).trans (C.standardLevi_le_normalizer P))
        (C.standardLeviTorusInclusion P t) : ℝ≥0) : ℝ) : ℂ) at hv
  have hne : ((NNReal.sqrt (HaarModulus.closedRestrictCharacter
      (C.standardLeviPrincipalSeriesBorel P).borel.U
      (C.standardLeviPrincipalSeriesBorel P).borel.closed_U
      (C.standardLeviPrincipalSeriesBorel P).borel.M
      (C.standardLeviPrincipalSeriesBorel P).borel.normalizes t : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero _
  rw [← hv]
  field_simp

open Classical in
/-- The square of the modulus of a standard radical at a diagonal similitude as a power of
`q`, given the residue degrees of the factors. -/
theorem closedRestrictCharacter_sq_eq_rpow (P : StandardLeviShape C.unitary) (q : ℕ)
    (hq : 1 < q) (degree : C.unitary.W → ℕ)
    (hdeg : ∀ w, (C.unitary.localData w).residueCardinality = q ^ degree w) (m : C.T) :
    ((HaarModulus.closedRestrictCharacter (C.standardRadical P) (C.isClosed_standardRadical P)
        C.T ((C.torus_le_standardLevi P).trans (C.standardLevi_le_normalizer P)) m : ℝ≥0ˣ) :
        ℝ) ^ 2 =
      (q : ℝ) ^ (-(∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          (degree w : ℝ) * ((C.diagonalOrd m w i - C.diagonalOrd m w j : ℤ) : ℝ) else 0)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast lt_trans Nat.zero_lt_one hq
  refine (C.closedRestrictCharacter_sq P C.T _ le_rfl m).trans ?_
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq0]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq0]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [C.diagEntryRatioAbs_eq m w i j, hdeg w]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
    congr 1
    push_cast
    ring
  · simp

open Classical in
theorem closedRestrictCharacter_sq_eq_rpow_of_eq (N : Subgroup C.G) (hN : IsClosed (N : Set C.G))
    (P : StandardLeviShape C.unitary) (hNP : N = C.standardRadical P)
    (hTN : C.T ≤ Subgroup.normalizer (N : Set C.G)) (q : ℕ) (hq : 1 < q)
    (degree : C.unitary.W → ℕ)
    (hdeg : ∀ w, (C.unitary.localData w).residueCardinality = q ^ degree w) (m : C.T) :
    ((HaarModulus.closedRestrictCharacter N hN C.T hTN m : ℝ≥0ˣ) : ℝ) ^ 2 =
      (q : ℝ) ^ (-(∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          (degree w : ℝ) * ((C.diagonalOrd m w i - C.diagonalOrd m w j : ℤ) : ℝ) else 0)) := by
  subst hNP
  exact C.closedRestrictCharacter_sq_eq_rpow P q hq degree hdeg m

open Classical in
/-- **The density identity in a standard Levi subgroup.** -/
theorem standardLevi_elementaryTraceDensity_mul_halfModulus (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary)
    {T : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)}
    (R : PrincipalSeries.RootData T)
    (hR : C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P))
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) :
    Jacquet.elementaryTraceDensity (C.standardLeviPrincipalSeriesBorel P).borel.U
        (C.standardLeviPrincipalSeriesBorel P).borel.M
        (C.standardLeviPrincipalSeriesBorel P).borel.closed_U
        (C.standardLeviPrincipalSeriesBorel P).borel.normalizes t *
      ((C.standardLeviPrincipalSeriesBorel P).borel.halfModulus t : ℂ) =
      PrincipalSeries.elementaryFactor R t := by
  obtain ⟨degree, hdeg, hex, h3, hsum⟩ := hR
  rw [ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus]
  let m : C.T := C.standardLeviTorusInclusion P t
  let τ := Multiplicative.toAdd (T.valuation t)
  let o : C.unitary.W → Fin n → ℤ := fun w i => C.diagonalOrd m w i
  let X : C.unitary.W → Fin n → Fin n → ℝ := fun w i j => (degree w : ℝ) * ((o w i - o w j : ℤ) : ℝ)
  let δP : ℝ≥0 := (HaarModulus.closedRestrictCharacter
    (C.standardLeviPrincipalSeriesBorel P).borel.U
    (C.standardLeviPrincipalSeriesBorel P).borel.closed_U
    (C.standardLeviPrincipalSeriesBorel P).borel.M
    (C.standardLeviPrincipalSeriesBorel P).borel.normalizes t : ℝ≥0)
  let δA : ℝ≥0 := (HaarModulus.closedRestrictCharacter (C.standardRadical P)
    (C.isClosed_standardRadical P) C.T
    ((C.torus_le_standardLevi P).trans (C.standardLevi_le_normalizer P)) m : ℝ≥0)
  let δB : ℝ≥0 := (HaarModulus.closedRestrictCharacter C.N C.principalSeriesBorel.borel.closed_U
    C.T C.principalSeriesBorel.borel.normalizes m : ℝ≥0)
  have hq : (0 : ℝ) < T.q := by exact_mod_cast lt_trans Nat.zero_lt_one T.one_lt_q
  have hpos (δ : ℝ≥0ˣ) : (0 : ℝ) < ((δ : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hδP : (0 : ℝ) < δP := hpos _
  have hδA : (0 : ℝ) < δA := hpos _
  have hδB : (0 : ℝ) < δB := hpos _
  -- the ratio of square roots
  have hrat : (NNReal.sqrt δP : ℝ) * (NNReal.sqrt δA : ℝ) = (NNReal.sqrt δB : ℝ) := by
    have h := C.standardLevi_sqrt_closedRestrictCharacter h2 P t
    exact_mod_cast h
  have hA := C.closedRestrictCharacter_sq_eq_rpow P T.q T.one_lt_q degree hdeg m
  have hB := C.closedRestrictCharacter_sq_eq_rpow_of_eq C.N C.principalSeriesBorel.borel.closed_U
    C.singletonShape C.N_eq_standardRadical_singletonShape C.principalSeriesBorel.borel.normalizes
    T.q T.one_lt_q degree hdeg m
  simp only [C.singletonShape_coordinateBlock, Fin.val_fin_lt] at hB
  -- the exponent difference is `4 ρ(τ)`
  have hexp : (∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n, if i < j then X w i j else 0) -
      (∑ w : C.unitary.W, ∑ i : Fin n, ∑ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          X w i j else 0) = 4 * R.rho τ := by
    let E := (Finset.univ : Finset (C.unitary.W × Fin n × Fin n)).filter
      (C.IsPositiveEntry (some P))
    have hcount := sum_degree_weight_eq E (fun e => degree e.1)
      (C.entryWeight T (C.standardLeviTorusInclusion P))
      (fun i => ⇑(R.root i)) (fun i => (R.kind i).residueDegree)
      (fun i => match R.kind i with | .reduced _ => 0 | .multipliable f => 4 * f)
      (fun i => (R.kind i).weightedMultiplicity)
      (fun e he => by
        obtain ⟨i, hi⟩ := hex e he
        exact ⟨i, hi.imp id fun ⟨_, _, h⟩ => h⟩)
      (fun a b hab => R.root_injective (DFunLike.coe_injective hab))
      (fun i => ⟨R.coroot i, by rw [R.coroot_pairing]; norm_num⟩)
      h3 (fun i => (hsum i).1) (fun i => (hsum i).2) R.positive_degree
      (fun i => by
        cases hk : R.kind i <;>
          simp only [PrincipalSeries.RankOneKind.weightedMultiplicity,
            PrincipalSeries.RankOneKind.residueDegree] <;> push_cast <;> ring) τ
    have hrho : 4 * R.rho τ =
        ∑ i, 2 * ((R.kind i).weightedMultiplicity : ℝ) * (R.root i τ : ℝ) := by
      unfold PrincipalSeries.RootData.rho
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrho, ← hcount, ← Finset.sum_sub_distrib, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpe : C.IsPositiveEntry (some P) (w, i, j) ↔
        i < j ∧ (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j := by
      simp [IsPositiveEntry]
    have hweight : (C.entryWeight T (C.standardLeviTorusInclusion P) (w, i, j) τ : ℝ) =
        ((o w i - o w j : ℤ) : ℝ) := by
      simp only [entryWeight, o, m, C.standardLevi_diagonalOrd_atUniformizer P T t]
      rfl
    by_cases hcb : (P.blocks w).coordinateBlock i < (P.blocks w).coordinateBlock j
    · have hij : i < j := GeneralLinear.BlockShape.lt_of_coordinateBlock_lt _ hcb
      have hne : ¬ C.IsPositiveEntry (some P) (w, i, j) := fun h => (ne_of_lt hcb) (hpe.mp h).2
      simp only [hij, hcb, hne, ↓reduceIte, Fin.val_fin_lt, sub_self]
    · by_cases heq : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
      · by_cases hij : i < j
        · have hp : C.IsPositiveEntry (some P) (w, i, j) := hpe.mpr ⟨hij, heq⟩
          simp only [hij, hcb, hp, ↓reduceIte, Fin.val_fin_lt, sub_zero, X, hweight]
        · have hne : ¬ C.IsPositiveEntry (some P) (w, i, j) := fun h => hij (hpe.mp h).1
          simp only [hij, hcb, hne, ↓reduceIte, Fin.val_fin_lt, sub_self]
      · have hlt : (P.blocks w).coordinateBlock j < (P.blocks w).coordinateBlock i :=
          lt_of_le_of_ne (not_lt.mp hcb) (Ne.symm heq)
        have hji : j < i := GeneralLinear.BlockShape.lt_of_coordinateBlock_lt _ hlt
        have hij : ¬ i < j := fun h => lt_asymm h hji
        have hne : ¬ C.IsPositiveEntry (some P) (w, i, j) := fun h => hij (hpe.mp h).1
        simp only [hij, hcb, hne, ↓reduceIte, Fin.val_fin_lt, sub_self]
  -- conclude: `(√δP)⁻¹ = √δA / √δB = q ^ ρ`
  have hsP : (0 : ℝ) < (NNReal.sqrt δP : ℝ) := by
    rw [Real.coe_sqrt]; exact Real.sqrt_pos.mpr hδP
  have hsA : (0 : ℝ) < (NNReal.sqrt δA : ℝ) := by
    rw [Real.coe_sqrt]; exact Real.sqrt_pos.mpr hδA
  have hsB : (0 : ℝ) < (NNReal.sqrt δB : ℝ) := by
    rw [Real.coe_sqrt]; exact Real.sqrt_pos.mpr hδB
  have hx : (NNReal.sqrt δP : ℝ)⁻¹ = (NNReal.sqrt δA : ℝ) / (NNReal.sqrt δB : ℝ) := by
    rw [← hrat]
    field_simp
  have hsqA : (NNReal.sqrt δA : ℝ) ^ 4 = (δA : ℝ) ^ 2 := by
    rw [Real.coe_sqrt, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hδA.le]
  have hsqB : (NNReal.sqrt δB : ℝ) ^ 4 = (δB : ℝ) ^ 2 := by
    rw [Real.coe_sqrt, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hδB.le]
  have hfour : ((NNReal.sqrt δA : ℝ) / (NNReal.sqrt δB : ℝ)) ^ 4 =
      ((T.q : ℝ) ^ R.rho τ) ^ 4 := by
    rw [div_pow, hsqA, hsqB]
    rw [hA, hB, ← Real.rpow_sub hq, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    have := hexp
    simp only [X, o] at this
    push_cast at this ⊢
    linarith
  have hxq : (NNReal.sqrt δA : ℝ) / (NNReal.sqrt δB : ℝ) = (T.q : ℝ) ^ R.rho τ :=
    (pow_left_inj₀ (div_pos hsA hsB).le (Real.rpow_nonneg hq.le _) (by norm_num)).mp hfour
  change ((NNReal.sqrt δP : ℝ) : ℂ)⁻¹ = (((T.q : ℝ) ^ R.rho τ : ℝ) : ℂ)
  rw [← Complex.ofReal_inv, hx, hxq]

end SimilitudeModel

end Langlands.BaseChange.Unitary
