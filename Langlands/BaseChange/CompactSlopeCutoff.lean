import Langlands.AllField.Group.GL.UnramifiedCharacter
import Langlands.BaseChange.ParabolicConjugateParahoric
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.Representation.Whittaker.Iwasawa
import Mathlib.Algebra.Polynomial.Lifts

/-! # The equal-slope restriction of a test function -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Matrix _root_.Polynomial ValuativeRel HarmonicAnalysis

universe u v

variable {F : Type u} [Field F] [ValuativeRel F]

/-- The coefficient criterion for a monic polynomial to have all roots of valuation one. -/
def HasUnitRoots (P : F[X]) : Prop :=
  (∀ i, P.coeff i ∈ (valuation F).integer) ∧ valuation F (P.coeff 0) = 1

private theorem coeff_mem_integer_iff_lifts (P : F[X]) :
    (∀ i, P.coeff i ∈ (valuation F).integer) ↔
      P ∈ Polynomial.lifts (algebraMap (valuation F).integer F) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h i
    exact ⟨⟨P.coeff i, h i⟩, rfl⟩
  · intro h i
    obtain ⟨a, ha⟩ := h i
    rw [← ha]
    exact a.property

/-- A product of monic polynomials has unit roots exactly when each factor does. -/
theorem hasUnitRoots_prod_iff {ι : Type v} [Fintype ι]
    (P : ι → F[X]) (hP : ∀ i, (P i).Monic) :
    HasUnitRoots (∏ i, P i) ↔ ∀ i, HasUnitRoots (P i) := by
  classical
  let : IsFractionRing (valuation F).integer F :=
    (Valuation.integer.integers (valuation F)).isFractionRing
  constructor
  · intro h
    have hcoeff : ∀ i j, (P i).coeff j ∈ (valuation F).integer := by
      obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).mp
        ((coeff_mem_integer_iff_lifts _).mp h.1)
      have hQm : Q.Monic := monic_of_injective (f := algebraMap (valuation F).integer F)
        Subtype.val_injective (by
        rw [hQ]
        exact monic_prod_of_monic _ _ fun i _ => hP i)
      intro i j
      have hdvd : P i ∣ Q.map (algebraMap (valuation F).integer F) := by
        rw [hQ]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨R, hR⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := F) hQm hdvd
      rw [(hP i).leadingCoeff, map_one, mul_one] at hR
      rw [← hR, Polynomial.coeff_map]
      exact (R.coeff j).property
    have hconst := h.2
    rw [Polynomial.coeff_zero_prod, map_prod] at hconst
    have hunit := (Finset.prod_eq_one_iff_of_le_one fun i _ =>
      (Valuation.mem_integer_iff _ _).mp (hcoeff i 0)).mp hconst
    exact fun i => ⟨hcoeff i, hunit i (Finset.mem_univ i)⟩
  · intro h
    refine ⟨(coeff_mem_integer_iff_lifts _).mpr ?_, ?_⟩
    · exact Subsemiring.prod_mem (Polynomial.lifts (algebraMap (valuation F).integer F))
        (f := P) fun i _ =>
        (coeff_mem_integer_iff_lifts _).mp (h i).1
    · simp only [Polynomial.coeff_zero_prod, map_prod, (h _).2, Finset.prod_const_one]

private theorem hasUnitRoots_map_iff {E : Type v} [Field E] [ValuativeRel E]
    (φ : F →+* E) (hφ : ∀ a b, vle (φ a) (φ b) ↔ vle a b) (P : F[X]) :
    HasUnitRoots (P.map φ) ↔ HasUnitRoots P := by
  have hle (x y : F) : valuation E (φ x) ≤ valuation E (φ y) ↔
      valuation F x ≤ valuation F y := by
    rw [← (valuation E).vle_iff_le, hφ, (valuation F).vle_iff_le]
  have hcoeff (x : F) : x ∈ (valuation F).integer ↔ φ x ∈ (valuation E).integer := by
    simpa only [Valuation.mem_integer_iff, map_one] using (hle x 1).symm
  have hunit (x : F) : valuation E (φ x) = 1 ↔ valuation F x = 1 := by
    rw [le_antisymm_iff, le_antisymm_iff]
    simpa only [map_one] using and_congr (hle x 1) (hle 1 x)
  simp only [HasUnitRoots, Polynomial.coeff_map, ← hcoeff, hunit]

private theorem hasUnitRoots_X_sub_C (x : F) :
    HasUnitRoots (X - C x) ↔ valuation F x = 1 := by
  have hzero : (X - C x).coeff 0 = -x := by simp
  refine ⟨fun h => by simpa only [hzero, Valuation.map_neg] using h.2, fun h => ?_⟩
  refine ⟨fun i => ?_, by simpa only [hzero, Valuation.map_neg] using h⟩
  by_cases hi : i = 0
  · subst i
    simp [hzero, Valuation.mem_integer_iff, h]
  · simp [Polynomial.coeff_sub, Polynomial.coeff_C, hi, Polynomial.coeff_X, apply_ite]

/-- The equal-slope locus tested by rescaling the `b`-th power by the scalar `c`. -/
def compactSlopeSet (n : ℕ) (c : Fˣ) (b : ℕ) : Set (GeneralLinear n F) :=
  {g | HasUnitRoots ((GeneralLinear.scalar c * g ^ b).val.charpoly)}

/-- The equal-slope locus is invariant under conjugation. -/
theorem mem_compactSlopeSet_conj_iff {n : ℕ} (c : Fˣ) (b : ℕ) (s g : GeneralLinear n F) :
    s⁻¹ * g * s ∈ compactSlopeSet n c b ↔ g ∈ compactSlopeSet n c b := by
  let A := MulAut.conj s⁻¹
  have hc : A (GeneralLinear.scalar c) = GeneralLinear.scalar c := by
    simp only [A, MulAut.conj_apply, inv_inv]
    rw [← Matrix.GeneralLinearGroup.scalar_commute c s⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  have he : GeneralLinear.scalar c * (A g) ^ b = A (GeneralLinear.scalar c * g ^ b) := by
    rw [map_mul, map_pow, hc]
  change HasUnitRoots ((GeneralLinear.scalar c * (A g) ^ b).val.charpoly) ↔ _
  rw [he]
  simp [A, compactSlopeSet]

/-- In a valuation-compatible diagonalization, membership is equivalent to each
rescaled diagonal entry having valuation one. -/
theorem mem_compactSlopeSet_iff_diagonal {E : Type v} [Field E] [ValuativeRel E] {n : ℕ}
    (φ : F →+* E) (hφ : ∀ a b, vle (φ a) (φ b) ↔ vle a b)
    (c : Fˣ) (b : ℕ) (g : GeneralLinear n F)
    (s : GeneralLinear n E) (d : Fin n → Eˣ)
    (hd : s⁻¹ * Matrix.GeneralLinearGroup.map φ g * s = Iwasawa.diagonalUnits d) :
    g ∈ compactSlopeSet n c b ↔ ∀ i, valuation E (φ (c : F) * (d i : E) ^ b) = 1 := by
  let e := Units.map φ.toMonoidHom c
  have hc : Matrix.GeneralLinearGroup.map φ (GeneralLinear.scalar c : GeneralLinear n F) =
      GeneralLinear.scalar e := by
    apply Units.ext
    ext i j
    by_cases hij : i = j <;> simp [e, GeneralLinear.scalar, Matrix.scalar_apply, hij]
  change HasUnitRoots ((GeneralLinear.scalar c * g ^ b).val.charpoly) ↔ _
  rw [← hasUnitRoots_map_iff φ hφ, ← Matrix.charpoly_map]
  change HasUnitRoots ((Matrix.GeneralLinearGroup.map φ
    (GeneralLinear.scalar c * g ^ b)).val.charpoly) ↔ _
  simp only [map_mul, map_pow, hc]
  change Matrix.GeneralLinearGroup.map φ g ∈ compactSlopeSet n e b ↔ _
  rw [← mem_compactSlopeSet_conj_iff e b s, hd]
  have hs : (GeneralLinear.scalar e : GeneralLinear n E) =
      Iwasawa.diagonalUnits fun _ => e := by
    apply Units.ext
    simp [GeneralLinear.scalar, Matrix.scalar_apply]
  change HasUnitRoots ((GeneralLinear.scalar e * (Iwasawa.diagonalUnits d) ^ b).val.charpoly) ↔ _
  rw [hs, ← map_pow, ← map_mul, Iwasawa.diagonalUnits_val, Matrix.charpoly_diagonal,
    hasUnitRoots_prod_iff _ (fun _ => monic_X_sub_C _)]
  refine forall_congr' fun i => ?_
  have heq : ((((fun _ : Fin n => e) * d ^ b) i : Eˣ) : E) =
      φ (c : F) * (d i : E) ^ b := by simp [e]
  rw [heq, hasUnitRoots_X_sub_C, map_mul, map_pow]

section Topology

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The equal-slope locus is clopen, so restriction preserves the test space. -/
theorem isClopen_compactSlopeSet (n : ℕ) (c : Fˣ) (b : ℕ) :
    IsClopen (compactSlopeSet n c b) := by
  let Q (g : GeneralLinear n F) := (GeneralLinear.scalar c * g ^ b).val.charpoly
  have hQ (i : ℕ) : Continuous fun g => (Q g).coeff i :=
    (continuous_matrix_charpoly_coeff i).comp
      (Units.continuous_val.comp (continuous_const.mul (continuous_pow b)))
  have huv : IsClopen {x : F | valuation F x = 1} := by
    have he : {x : F | valuation F x = 1} =
        ((valuation F).integer : Set F) \ {x : F | valuation F x < 1} := by
      ext x
      change valuation F x = 1 ↔ x ∈ (valuation F).integer ∧ ¬ valuation F x < 1
      rw [Valuation.mem_integer_iff, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    rw [he]
    have hball : IsClopen {x : F | (valuation F).restrict x < 1} :=
      (valuation F).isClopen_ball 1
    exact (valuation F).isClopen_integer.diff (by
      simpa only [Valuation.restrict_lt_one_iff] using hball)
  have hset : compactSlopeSet n c b =
      (⋂ i : Fin (n + 1), (fun g => (Q g).coeff i) ⁻¹' ((valuation F).integer : Set F)) ∩
        (fun g => (Q g).coeff 0) ⁻¹' {x : F | valuation F x = 1} := by
    ext g
    simp only [compactSlopeSet, HasUnitRoots, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
    refine and_congr_left fun _ => ⟨fun h i => h i, fun h i => ?_⟩
    by_cases hi : i < n + 1
    · exact h ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q g) ?_]
      · exact (valuation F).integer.zero_mem
      · rw [Matrix.charpoly_natDegree_eq_dim]
        simp only [Fintype.card_fin]
        omega
  rw [hset]
  exact (isClopen_iInter_of_finite fun i : Fin (n + 1) =>
    (valuation F).isClopen_integer.preimage (hQ i)).inter (huv.preimage (hQ 0))

/-- Restrict a test function to one equal-slope locus. -/
def compactSlopeCutoff (n : ℕ) (c : Fˣ) (b : ℕ) :
    SchwartzBruhat (GeneralLinear n F) →ₗ[ℂ] SchwartzBruhat (GeneralLinear n F) :=
  SchwartzBruhat.cutoff (isClopen_compactSlopeSet n c b)

/-- For an element on the equal-slope locus the rescaled power has determinant order zero. -/
theorem determinantOrder_of_mem_compactSlopeSet {n : ℕ} {c : Fˣ} {b : ℕ} {a : ℤ}
    (hc : (LocalFieldData.ofInstances F).ord (c : F) = -a)
    {g : GeneralLinear n F} (hg : g ∈ compactSlopeSet n c b) :
    (b : ℤ) * (LocalFieldData.ofInstances F).ord (determinant g : Fˣ) = a * (n : ℤ) := by
  let T := LocalFieldData.ofInstances F
  let m : GeneralLinear n F := GeneralLinear.scalar c * g ^ b
  have hval : valuation F m.val.det = 1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul]
    exact hg.2
  have hord : (T.ordUnits (determinant m)).toAdd = 0 := by
    change -WithZero.log
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F m.val.det)) = 0
    rw [hval, map_one, WithZero.log_one, neg_zero]
  simp only [m, map_mul, GeneralLinear.determinant, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, map_pow] at hord
  change n • T.ord (c : F) + b • T.ord (determinant g : Fˣ) = 0 at hord
  rw [nsmul_eq_mul, nsmul_eq_mul] at hord
  change T.ord (c : F) = -a at hc
  rw [hc, mul_neg] at hord
  rw [mul_comm a]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hord)

end Topology

omit [ValuativeRel F] in
/-- The characteristic polynomial of an upper block triangular element is the product
of the characteristic polynomials of its Levi projections. -/
theorem charpoly_eq_prod_leviProjection {n : ℕ} (B : BlockShape n) (p : B.parabolic F) :
    p.val.val.charpoly = ∏ i, (B.leviProjection F p i).val.charpoly := by
  classical
  let Q : Matrix B.Index B.Index F := p.val.val.submatrix B.indexEquiv B.indexEquiv
  have hQ : Q.BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    exact (B.mem_parabolic_iff F p.val).1 p.property i j a b hij
  have hchar := ParabolicConjugateParahoric.charpoly_eq_prod_of_blockTriangular hQ
  rw [← Matrix.charpoly_reindex B.indexEquiv.symm p.val.val]
  change Q.charpoly = _
  rw [hchar]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.charpoly_reindex (Equiv.sigmaSubtype (β := fun j : Fin B.length => Fin (B.size j)) i)]
  congr 1

/-- The normalized power of a parabolic element is on the equal-slope locus exactly when
all its diagonal blocks are on that locus for the same scalar and exponent. -/
theorem mem_compactSlopeSet_iff_leviProjection {n : ℕ} (B : BlockShape n)
    (p : B.parabolic F) (c : Fˣ) (b : ℕ) :
    p.val ∈ compactSlopeSet n c b ↔
      ∀ i, B.leviProjection F p i ∈ compactSlopeSet (B.size i) c b := by
  let s : B.parabolic F := ⟨GeneralLinear.scalar c, by
    rw [B.mem_parabolic_iff]
    intro i j a a' hij
    have hne : B.index i a ≠ B.index j a' := fun h =>
      (ne_of_gt hij) (congrArg Sigma.fst (B.indexEquiv.injective h))
    simp [GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne]⟩
  have hs (i : Fin B.length) : B.leviProjection F s i = GeneralLinear.scalar c := by
    apply Units.ext
    ext a a'
    simp [s, GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      B.leviProjection_apply, (B.index i).injective.eq_iff]
  change HasUnitRoots ((s * p ^ b).val.val.charpoly) ↔ _
  rw [charpoly_eq_prod_leviProjection, hasUnitRoots_prod_iff _ fun _ => Matrix.charpoly_monic _]
  simp only [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, hs, compactSlopeSet, Set.mem_ofPred_eq]

end Langlands.BaseChange
