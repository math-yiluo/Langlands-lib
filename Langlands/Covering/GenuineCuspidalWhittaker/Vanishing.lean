import Langlands.Covering.GenuineCuspidalWhittaker.Columns
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement

/-!
# Vanishing of cuspidal functions on covers with vanishing Whittaker coefficient

Let `p : E →* GL_{r+1}(𝔸_K)` be a cover with a lift `s` of `GL_{r+1}(K)`, lifts `U` of the
standard block unipotent radicals, and a compatible homomorphic lift `L` of `N(𝔸_K)`
(`CompatibleBorelLift`). Let `H` be a subgroup of `E` containing `L(N(𝔸_K))` and the lifts of the
rational points of the mirabolic subgroup, and let `ψ` be a nontrivial continuous character of
`𝔸_K` trivial on `K`. If a continuous function `φ` on `E`, left invariant under `s(GL_{r+1}(K))`,
has vanishing constant terms along all the lifted radicals at the points of `H`, and its Whittaker
coefficient `borelWhittakerCoefficient U ψ φ` vanishes at the points of `H`, then `φ` vanishes on
`H` (`eq_zero_of_borelWhittakerCoefficient_eq_zero`).

This is the Piatetski-Shapiro argument for covers. The character `ψ` is `x ↦ ψ_K(a₀ x)` for some
`a₀ ∈ K` with `a₀ ≠ 0` (`exists_eq_adelicCharacter_mul_ne_zero`). Each step of `borelWhittakerCoefficient` along a block
of shape `(c + 1, r - c)` is the column coefficient `colCoeff` along column `c + 1`, because the
function averaged transforms under the remaining columns by `ψ`
(`blockWhittakerAverage_eq_colCoeff`), and each column coefficient step preserves the properties
used and detects nonvanishing (`eq_zero_of_colCoeff_eq_zero`).
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u v

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic.CuspidalWhittaker
open Langlands.KazhdanPatterson

/-! ### Characters of `𝔸_K / K` -/

section Character

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- Every continuous character `ψ` of `𝔸_K` trivial on `K` is `x ↦ ψ_K(a₀ x)` for some `a₀ ∈ K`,
`ψ_K = adelicCharacter K`: by Fourier uniqueness some Fourier coefficient of `ψ` is nonzero, and a
nonzero integral of the character `ψ · ψ̄_K(a₀ ·)` over `𝔸_K / K` forces it to be trivial. -/
theorem exists_eq_adelicCharacter_mul (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) :
    ∃ a₀ : K, ∀ x, ψ x = adelicCharacter K (algebraMap K (Adeles K) a₀ * x) := by
  set f : (Fin 1 → Adeles K) → ℂ := fun y => (ψ (y 0) : ℂ) with hf
  have hfper : IsPeriodic f := by
    intro y k
    simp only [hf, Pi.add_apply, ratVec_apply, AddChar.map_add_eq_mul, hψK, mul_one]
  have hfc : Continuous f := continuous_subtype_val.comp (hψc.comp (continuous_apply 0))
  obtain ⟨a, ha⟩ : ∃ a, fourierCoeff f a ≠ 0 := by
    by_contra! hcon
    have h0 := eq_zero_of_fourierCoeff_eq_zero hfper hfc hcon 0
    simp [hf] at h0
  have hmulf : ∀ y t, f (y + t) = f y * f t := by
    intro y t
    simp only [hf, Pi.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hχ : ∀ t, f t * conj (pairingCharacter a t) = 1 := by
    intro t
    have key := torusIntegral_add_right
      (hfper.mul (isPeriodic_conj_pairingCharacter a)) t
    have hsplit : ∀ y, f (y + t) * conj (pairingCharacter a (y + t)) =
        f y * conj (pairingCharacter a y) * (f t * conj (pairingCharacter a t)) := by
      intro y
      rw [hmulf, pairingCharacter_add_right, map_mul]
      ring
    simp_rw [hsplit] at key
    rw [torusIntegral_mul_const] at key
    have h1 : fourierCoeff f a * (f t * conj (pairingCharacter a t)) = fourierCoeff f a * 1 := by
      rw [mul_one]
      exact key
    exact mul_left_cancel₀ ha h1
  refine ⟨a 0, fun x => ?_⟩
  have h1 := hχ (fun _ => x)
  have hpc : pairingCharacter a (fun _ => x) =
      (adelicCharacter K (algebraMap K (Adeles K) (a 0) * x) : ℂ) := by
    simp only [pairingCharacter, Fin.sum_univ_one]
  rw [hpc] at h1
  change (ψ x : ℂ) * conj (adelicCharacter K (algebraMap K (Adeles K) (a 0) * x) : ℂ) = 1 at h1
  set z := adelicCharacter K (algebraMap K (Adeles K) (a 0) * x)
  have hn : conj (z : ℂ) * (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  apply Circle.coe_inj.mp
  calc (ψ x : ℂ) = (ψ x : ℂ) * (conj (z : ℂ) * (z : ℂ)) := by rw [hn, mul_one]
    _ = ((ψ x : ℂ) * conj (z : ℂ)) * (z : ℂ) := by ring
    _ = z := by rw [h1, one_mul]

/-- A nontrivial such character is `x ↦ ψ_K(a₀ x)` with `a₀ ≠ 0`. -/
theorem exists_eq_adelicCharacter_mul_ne_zero (ψ : AddChar (Adeles K) Circle)
    (hψc : Continuous ψ) (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ a₀ : K, a₀ ≠ 0 ∧ ∀ x, ψ x = adelicCharacter K (algebraMap K (Adeles K) a₀ * x) := by
  obtain ⟨a₀, ha₀⟩ := exists_eq_adelicCharacter_mul ψ hψc hψK
  refine ⟨a₀, fun h0 => ?_, ha₀⟩
  obtain ⟨x, hx⟩ := hψ1
  apply hx
  rw [ha₀, h0, map_zero, zero_mul, AddChar.map_zero_eq_one]

end Character

/-! ### Matrix identities -/

section Matrices

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A block element with first block column `col` is a block element without that column times a
column element. -/
theorem blkUnit_eq_mul_colUnit (col : Fin n) {c' : ℕ} (hc' : (col : ℕ) ≤ c')
    (Y : Fin n × Fin n → R) :
    blkUnit (col : ℕ) c' Y =
      blkUnit (col : ℕ) c' (updateCol Y col 0) * colUnit col (fun i => Y (i, col)) := by
  refine (sqZeroUnit_mul_eq _ _ _ ?_ ?_).symm
  · ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [blkMat_apply, colMat_apply]
    by_cases h2 : (j : ℕ) < col ∧ (k : ℕ) = col
    · rw [ite_eq_right (fun h1 => by omega), zero_mul]
    · rw [ite_eq_right h2, mul_zero]
  · ext i j
    rw [Matrix.add_apply, blkMat_apply, blkMat_apply, colMat_apply]
    by_cases hj : j = col
    · have hjn : (j : ℕ) = col := by rw [hj]
      have hY : updateCol Y col 0 (i, j) = 0 := by simp [updateCol, hj]
      have hv : Y (i, j) = Y (i, col) := by rw [hj]
      rw [hY, hv]
      by_cases hi : (i : ℕ) < col
      · rw [ite_eq_left ⟨hi, by omega, by omega⟩, ite_eq_left ⟨hi, hjn⟩,
          ite_eq_left ⟨hi, by omega, by omega⟩, zero_add]
      · rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1),
          ite_eq_right (fun h => hi h.1), add_zero]
    · have hY : updateCol Y col 0 (i, j) = Y (i, j) := by simp [updateCol, hj]
      have hj' : (j : ℕ) ≠ col := fun e => hj (Fin.ext e)
      have hc0 : (if (i : ℕ) < col ∧ (j : ℕ) = col then Y (i, col) else 0) = 0 :=
        ite_eq_right (fun h => hj' h.2)
      rw [hY, hc0, add_zero]

theorem isUpperColId_blkUnit_updateCol (col : Fin n) (c' : ℕ) (Y : Fin n × Fin n → R) :
    IsUpperColId (col : ℕ) (blkUnit (col : ℕ) c' (updateCol Y col 0)).val := by
  intro i j hij
  rw [blkUnit_val, Matrix.add_apply, blkMat_apply]
  split_ifs with h1
  · have hj : j = col := Fin.ext (by omega)
    simp [updateCol, hj]
  · rw [add_zero]

end Matrices

/-! ### Block averages and column coefficients -/

section Fold

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}

theorem truncCols_eq_self {T : Type*} [CommRing T] (X : Fin (r + 1) × Fin (r + 1) → T) :
    truncCols r X = X :=
  funext fun q => ite_eq_left (Nat.le_of_lt_succ q.2.isLt)

theorem superSum_blkUnit (c c' : ℕ) (X : Fin (r + 1) × Fin (r + 1) → Adeles K) :
    superSum c (blkUnit c c' X : AdelicGL K (r + 1)) = 0 := by
  unfold superSum
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [blkUnit_val, Matrix.add_apply, blkMat_apply,
      ite_eq_right (fun h => by simp only [Fin.val_castSucc] at h; omega), add_zero,
      Matrix.one_apply_ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne]
  · rfl

theorem exists_blockPart_eq {T : Type*} [Zero T] {m : ℕ} (hab : m + (r + 1 - m) = r + 1)
    (M : Matrix (Fin m) (Fin (r + 1 - m)) T) : ∃ Z, blockPart hab Z = M := by
  refine ⟨fun q => match (blockIndex hab).symm q.1, (blockIndex hab).symm q.2 with
    | Sum.inl a', Sum.inr b' => M a' b'
    | _, _ => 0, ?_⟩
  ext a b
  change (match (blockIndex hab).symm (blockIndex hab (Sum.inl a)),
    (blockIndex hab).symm (blockIndex hab (Sum.inr b)) with
    | Sum.inl a', Sum.inr b' => M a' b'
    | _, _ => 0) = M a b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K (r + 1)} {s : RationalGL K (r + 1) →* E} {U : UnipotentLiftFamily p s}

namespace CompatibleBorelLift

variable {L : CompatibleBorelLift U} {a₀ : K}

/-- Under the transformation law at level `c + 1`, a block translate over the columns `≥ c + 1`
reduces to the translate by its column `c + 1`. -/
theorem Equivariant.blkLift_mul {c : ℕ} (h : c < r) {F : E → ℂ}
    (hFe : L.Equivariant a₀ (c + 1) F) (Y : Fin (r + 1) × Fin (r + 1) → Adeles K) (x : E) :
    F (L.blkLift (c + 1) r Y * x) = F (L.colLift (colIdx c h) (colProj (colIdx c h) Y) * x) := by
  have hsplit : L.blkLift (c + 1) r Y =
      L.toHom ⟨blkUnit (c + 1) r (updateCol Y (colIdx c h) 0), blkUnit_mem_upperUnipotent _ _ _⟩ *
        L.colLift (colIdx c h) (colProj (colIdx c h) Y) := by
    rw [blkLift, colLift, ← map_mul]
    exact L.toHom_eq_of_val (blkUnit_eq_mul_colUnit (colIdx c h) (by simp; omega) Y)
  rw [hsplit, mul_assoc, hFe ⟨blkUnit (c + 1) r (updateCol Y (colIdx c h) 0),
    blkUnit_mem_upperUnipotent _ _ _⟩ _ (isUpperColId_blkUnit_updateCol (colIdx c h) r Y)]
  rw [show superSum (c + 1) ((⟨blkUnit (c + 1) r (updateCol Y (colIdx c h) 0),
      blkUnit_mem_upperUnipotent _ _ _⟩ : upperUnipotent (r + 1) (Adeles K)) :
        AdelicGL K (r + 1)) = 0 from superSum_blkUnit (c + 1) r _,
    mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- A block average of shape `(r + 1, 0)` is the function itself. -/
theorem blockWhittakerAverage_zero {a : ℕ} (u : AdelicBlockUnipotent K a 0 →* E)
    (ψ : AddChar (Adeles K) Circle) (F : E → ℂ) (e : E) :
    blockWhittakerAverage u ψ F e = F e := by
  let : MeasurableSpace (Matrix (Fin a) (Fin 0) (AdeleQuotient K)) := borel _
  have hconst : ∀ X : Matrix (Fin a) (Fin 0) (AdeleQuotient K),
      (ψ (-blockSimpleRootEntry (matrixLift X)) : ℂ) * constantTermIntegrand u F e X = F e := by
    intro X
    have h0 : matrixLift X = 0 := Subsingleton.elim _ _
    rw [constantTermIntegrand, h0, blockSimpleRootEntry, dite_eq_right (fun h => absurd h.2 (lt_irrefl 0)),
      neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, ofAdd_zero, map_one, one_mul]
  unfold blockWhittakerAverage
  simp_rw [hconst]
  rw [integral_const]
  simp

/-- **A block average is a column coefficient.** For a function `F` with the level-`c + 1`
properties, the average of `F` along the lifted radical of shape `(c + 1, r - c)` twisted by `ψ̄` of
its simple root entry, `ψ = ψ_K(a₀ ·)`, is the column coefficient along column `c + 1`. -/
theorem blockWhittakerAverage_eq_colCoeff (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψ : ∀ x, ψ x = adelicCharacter K (algebraMap K (Adeles K) a₀ * x))
    {a b : ℕ} (hab : a + b = r + 1) (ha : 0 < a) (hb : 0 < b) {F : E → ℂ}
    (hFc : Continuous F) (hFi : RationalMirInvariant s a F) (hFe : L.Equivariant a₀ a F)
    (e : E) : blockWhittakerAverage (U.lift hab) ψ F e = L.colCoeff a₀ (a - 1) F e := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain rfl : b = r + 1 - (c + 1) := by omega
  have h : c < r := by omega
  rw [Nat.add_sub_cancel]
  let : MeasurableSpace (Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) (AdeleQuotient K)) :=
    borel _
  have : BorelSpace (Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K (c + 1) (r + 1 - (c + 1))
  have : SecondCountableTopology
      (Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) (AdeleQuotient K)) :=
    inferInstanceAs (SecondCountableTopology (Fin (c + 1) → Fin (r + 1 - (c + 1)) → AdeleQuotient K))
  have hψrat : ∀ k : K, ψ (-algebraMap K (Adeles K) k) = 1 := by
    intro k
    rw [← map_neg, hψ, ← map_mul, adelicCharacter_algebraMap]
  have hψneg : ∀ x, (ψ (-x) : ℂ) = conj (adelicCharacter K (algebraMap K (Adeles K) a₀ * x) : ℂ) := by
    intro x
    rw [hψ, mul_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hentry : ∀ M : Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) (Adeles K),
      blockSimpleRootEntry M = M ⟨c, Nat.lt_succ_self c⟩ ⟨0, by omega⟩ :=
    fun M => dite_eq_left ⟨Nat.succ_pos c, by omega⟩
  -- Block translates reduce to column translates.
  have hblk : ∀ (Y : Fin (r + 1) × Fin (r + 1) → Adeles K) (x : E),
      F (U.lift hab (Multiplicative.ofAdd (blockPart hab Y)) * x) =
        F (L.colLift (colIdx c h) (colProj (colIdx c h) Y) * x) := by
    intro Y x
    have hl := L.blkLift_eq_lift hab r Y
    rw [truncCols_eq_self] at hl
    rw [← hl, hFe.blkLift_mul h]
  have hrat : ∀ (C : Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) K) (x : E),
      F (U.lift hab (Multiplicative.ofAdd (C.map (diagonal K))) * x) = F x := by
    intro C x
    obtain ⟨Z, hZ⟩ := exists_blockPart_eq hab C
    have hZ' : C.map (diagonal K) = blockPart hab (ratVec Z) := by
      rw [← hZ]
      ext a' b'
      rfl
    rw [hZ', hblk]
    exact hFi.colLift L (colIdx c h) le_rfl (fun i => Z (i, colIdx c h)) x
  -- The integrand on the quotient and its value at a representative.
  set G : Matrix (Fin (c + 1)) (Fin (r + 1 - (c + 1))) (AdeleQuotient K) → ℂ := fun X =>
    (ψ (-blockSimpleRootEntry (matrixLift X)) : ℂ) * constantTermIntegrand (U.lift hab) F e X
    with hG
  have hdesc : ∀ M, G (matrixQuotientMap M) =
      (ψ (-blockSimpleRootEntry M) : ℂ) * F (U.lift hab (Multiplicative.ofAdd M) * e) := by
    intro M
    obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
      (matrixQuotientMap_matrixLift (matrixQuotientMap M)).symm
    simp only [hG, constantTermIntegrand]
    rw [hC, ofAdd_add, map_mul, mul_assoc, hrat, hentry, hentry, Matrix.add_apply,
      Matrix.map_apply, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, hψrat, Circle.coe_one,
      one_mul]
  have hGc : Continuous G := by
    rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) (c + 1) (r + 1 - (c + 1))).continuous_comp_iff]
    have hcomp : G ∘ matrixQuotientMap = fun M =>
        (ψ (-blockSimpleRootEntry M) : ℂ) * F (U.lift hab (Multiplicative.ofAdd M) * e) :=
      funext hdesc
    rw [hcomp]
    simp only [hentry]
    exact (continuous_subtype_val.comp (hψc.comp (continuous_neg.comp
      ((continuous_apply _).comp (continuous_apply _))))).mul
      (hFc.comp (((U.continuous_lift hab).comp continuous_ofAdd).mul continuous_const))
  have hpt : ∀ t, G (blockPartHom hab t) =
      F (L.colLift (colIdx c h) (colProj (colIdx c h) (torusLift t)) * e) *
        conj (pairingCharacter (Pi.single (charIdx c h) a₀) (colProj (colIdx c h) (torusLift t))) := by
    intro t
    have hmk : blockPartHom hab t = matrixQuotientMap (blockPart hab (torusLift t)) := by
      ext a' b'
      exact (congrFun (torusMk_torusLift t) _).symm
    rw [hmk, hdesc, hblk, hentry, hψneg, pairingCharacter_single]
    exact mul_comm _ _
  have hμ : blockWhittakerAverage (U.lift hab) ψ F e =
      ∫ X, G X ∂(matrixQuotientHaar K (c + 1) (r + 1 - (c + 1))) := rfl
  rw [hμ, ← integral_comp_surjective (torusHaar K (Fin (r + 1) × Fin (r + 1)))
    (matrixQuotientHaar K (c + 1) (r + 1 - (c + 1))) (blockPartHom hab)
    (continuous_blockPartHom hab) (surjective_blockPartHom hab) hGc]
  simp_rw [hpt]
  change torusIntegral (Fin (r + 1) × Fin (r + 1)) (fun Y =>
      F (L.colLift (colIdx c h) (colProj (colIdx c h) Y) * e) *
        conj (pairingCharacter (Pi.single (charIdx c h) a₀) (colProj (colIdx c h) Y))) = _
  rw [colCoeff_eq L a₀ h]
  unfold fourierCoeff
  exact torusIntegral_comp
    ((isPeriodic_col h hFi e).mul (isPeriodic_conj_pairingCharacter _))
    ((continuous_col_apply h hFc e).mul (continuous_conj_pairingCharacter _))
    (preservesRational_colProj (colIdx c h)) (continuous_colProj (colIdx c h))
    (surjective_colProj (colIdx c h))

/-! ### The induction -/

variable (L a₀) in
/-- The properties of the level `c` carried through the induction: continuity, left invariance
under the lifts of the rational points of `Mir(c)`, vanishing of the block integrals at the points
of `H`, and the transformation law under the columns `> c`. -/
structure LevelProps (H : Subgroup E) (c : ℕ) (F : E → ℂ) : Prop where
  continuous : Continuous F
  invariant : RationalMirInvariant s c F
  vanishing : L.BlockVanishing H c F
  equivariant : L.Equivariant a₀ c F

/-- The column coefficient along column `c + 1` carries the properties of the level `c + 1` to
the level `c`. -/
theorem LevelProps.colCoeff {H : Subgroup E} (hH : ∀ u, L.toHom u ∈ H) {c : ℕ} (h : c < r)
    {F : E → ℂ} (hF : L.LevelProps a₀ H (c + 1) F) :
    L.LevelProps a₀ H c (L.colCoeff a₀ c F) where
  continuous := continuous_colCoeff hF.continuous hF.invariant
  invariant := mirInvariant_colCoeff h hF.continuous hF.invariant
  vanishing := blockVanishing_colCoeff hH h hF.continuous hF.invariant hF.vanishing
  equivariant := equivariant_colCoeff h hF.invariant hF.equivariant

/-- The block integral over the columns `≥ m` is the integral defining the constant term along
the lifted radical of shape `(m, r + 1 - m)`. -/
theorem torusIntegral_blkLift_eq_constantTerm {m : ℕ} (hab : m + (r + 1 - m) = r + 1)
    {φ : E → ℂ} (hφc : Continuous φ) (hφ : ∀ γ e, φ (s γ * e) = φ e) (e : E) :
    torusIntegral (Fin (r + 1) × Fin (r + 1)) (fun X => φ (L.blkLift m r X * e)) =
      ∫ X, constantTermIntegrand (U.lift hab) φ e X ∂(matrixQuotientHaar K m (r + 1 - m)) := by
  let : MeasurableSpace (Matrix (Fin m) (Fin (r + 1 - m)) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin m) (Fin (r + 1 - m)) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K m (r + 1 - m)
  have : SecondCountableTopology (Matrix (Fin m) (Fin (r + 1 - m)) (AdeleQuotient K)) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin (r + 1 - m) → AdeleQuotient K))
  have hpt : ∀ t : Fin (r + 1) × Fin (r + 1) → AdeleQuotient K,
      φ (L.blkLift m r (torusLift t) * e) =
        constantTermIntegrand (U.lift hab) φ e (blockPartHom hab t) := by
    intro t
    have hmk : blockPartHom hab t = matrixQuotientMap (blockPart hab (torusLift t)) := by
      ext a' b'
      exact (congrFun (torusMk_torusLift t) _).symm
    rw [L.blkLift_eq_lift hab r, truncCols_eq_self, hmk,
      constantTermIntegrand_mk (U.lift_rational hab) hφ]
  unfold torusIntegral
  simp_rw [hpt]
  exact integral_comp_surjective (torusHaar K (Fin (r + 1) × Fin (r + 1)))
    (matrixQuotientHaar K m (r + 1 - m)) (blockPartHom hab) (continuous_blockPartHom hab)
    (surjective_blockPartHom hab)
    (continuous_constantTermIntegrand (U.lift_rational hab) hφ hφc (U.continuous_lift hab) e)

/-- A continuous function, left invariant under `s(GL_{r+1}(K))`, whose constant terms along the
lifted radicals vanish at the points of `H`, has the properties of the level `r`. -/
theorem levelProps_top {H : Subgroup E} {φ : E → ℂ} (hφc : Continuous φ)
    (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (hct : ∀ (a b : ℕ) (h : a + b = r + 1), 0 < a → 0 < b → ∀ e ∈ H,
      ∫ X, constantTermIntegrand (U.lift h) φ e X ∂(matrixQuotientHaar K a b) = 0) :
    L.LevelProps a₀ H r φ where
  continuous := hφc
  invariant := fun γ _ e => hφ γ e
  vanishing := by
    intro m hm1 hmr e he
    have hab : m + (r + 1 - m) = r + 1 := by omega
    rw [L.torusIntegral_blkLift_eq_constantTerm hab hφc hφ e]
    exact hct m (r + 1 - m) hab (by omega) (by omega) e he
  equivariant := by
    intro u e hu
    have hu1 : u = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      exact hu i j (Or.inr (by omega))
    have hs : superSum r (u : AdelicGL K (r + 1)) = 0 := by
      unfold superSum
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [hs, hu1, map_one, one_mul, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- The partial folds of a left fold. -/
theorem foldl_take_succ {α β : Type*} (f : β → α → β) (b : β) (l : List α) (j : ℕ)
    (hj : j < l.length) : (l.take (j + 1)).foldl f b = f ((l.take j).foldl f b) l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

variable (L) in
/-- **Piatetski-Shapiro's argument on covers.** Let `φ` be a continuous function on `E`, left
invariant under `s(GL_{r+1}(K))`, whose constant terms along all the lifted radicals vanish at the
points of `H`, where `H` contains `L(N(𝔸_K))` and the lifts of the rational points of the
mirabolic subgroup. If the Whittaker coefficient of `φ` for a nontrivial continuous character `ψ`
of `𝔸_K` trivial on `K` vanishes at the points of `H`, then `φ` vanishes on `H`. -/
theorem eq_zero_of_borelWhittakerCoefficient_eq_zero {H : Subgroup E}
    (hH : ∀ u, L.toHom u ∈ H) (hHs : ∀ γ : RationalGL K (r + 1), IsMir r γ.val → s γ ∈ H)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) {φ : E → ℂ}
    (hφc : Continuous φ) (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (hct : ∀ (a b : ℕ) (h : a + b = r + 1), 0 < a → 0 < b → ∀ e ∈ H,
      ∫ X, constantTermIntegrand (U.lift h) φ e X ∂(matrixQuotientHaar K a b) = 0)
    (hW : ∀ e ∈ H, borelWhittakerCoefficient U ψ φ e = 0) : ∀ e ∈ H, φ e = 0 := by
  obtain ⟨a₀, ha₀, hψ⟩ := exists_eq_adelicCharacter_mul_ne_zero ψ hψc hψK hψ1
  obtain ⟨G, hG⟩ : ∃ G : ℕ → E → ℂ, G = fun j => ((List.finRange (r + 1)).take j).foldl
      (fun Φ k => blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Φ) φ :=
    ⟨_, rfl⟩
  have hGs : ∀ j (hj : j < r + 1), G (j + 1) =
      blockWhittakerAverage (U.lift (Nat.sub_add_cancel hj.le)) ψ (G j) := by
    intro j hj
    rw [hG]
    dsimp only
    rw [foldl_take_succ _ _ _ j (by rw [List.length_finRange]; exact hj), List.getElem_finRange]
  have hG1 : G 1 = φ := by
    rw [hGs 0 (Nat.succ_pos r)]
    funext e
    rw [blockWhittakerAverage_zero, hG]
    rfl
  have hGr : G (r + 1) = borelWhittakerCoefficient U ψ φ := by
    rw [hG]
    dsimp only
    rw [List.take_of_length_le (by rw [List.length_finRange])]
    rfl
  have hstep : ∀ j, 1 ≤ j → j ≤ r → L.LevelProps a₀ H (r + 1 - j) (G j) →
      G (j + 1) = L.colCoeff a₀ (r - j) (G j) := by
    intro j hj1 hjr hP
    rw [hGs j (by omega)]
    funext e
    rw [blockWhittakerAverage_eq_colCoeff (L := L) ψ hψc hψ (Nat.sub_add_cancel (by omega))
      (by omega) hj1 hP.continuous hP.invariant hP.equivariant e,
      show r + 1 - j - 1 = r - j by omega]
  have hprops : ∀ j, 1 ≤ j → j ≤ r + 1 → L.LevelProps a₀ H (r + 1 - j) (G j) := by
    intro j hj1 hjr
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hG1, show r + 1 - (0 + 1) = r by omega]
        exact L.levelProps_top hφc hφ hct
      · have hP := ih hj (by omega)
        rw [hstep j hj (by omega) hP, show r + 1 - (j + 1) = r - j by omega]
        rw [show r + 1 - j = r - j + 1 by omega] at hP
        exact hP.colCoeff hH (by omega)
  have hdesc : ∀ d, d ≤ r → (∀ e ∈ H, G (d + 1) e = 0) → ∀ e ∈ H, G 1 e = 0 := by
    intro d
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
      intro hd h0
      apply ih (by omega)
      intro e he
      have hP := hprops (d + 1) (by omega) (by omega)
      rw [show r + 1 - (d + 1) = r - (d + 1) + 1 by omega] at hP
      rw [hstep (d + 1) (by omega) (by omega)
        (by rw [show r + 1 - (d + 1) = r - (d + 1) + 1 by omega]; exact hP)] at h0
      exact eq_zero_of_colCoeff_eq_zero hHs ha₀ (by omega) hP.continuous hP.invariant
        hP.vanishing h0 he
  intro e he
  have h1 := hdesc r le_rfl (fun e he => by rw [hGr]; exact hW e he) e he
  rwa [hG1] at h1

end CompatibleBorelLift

end Fold

end Langlands.Covering.GenuineAutomorphic
