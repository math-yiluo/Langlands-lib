import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.LayerSplitting

/-! # Factorization of the relative discriminant over the layers of the radical

For a standard Levi element `x` of a similitude model over a field `F` of characteristic
zero, the determinant over `F` of the operator defining the relative discriminant
`C.relativeDiscriminantAbs P x` factors as
`± ∏_k det(Ad x | V_k)² · det(1 - Ad x⁻¹ | V_k)⁴`,
where `V_k` is the space of skew-adjoint matrices supported on the blocks at distance
`k + 1` above the diagonal. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n)

/-! ### The trace form -/

/-- The traces of the components of a matrix. -/
def traceVector (A : C.unitary.R) : C.M := fun w => Matrix.trace (A w)

theorem traceVector_add (A B : C.unitary.R) :
    C.traceVector (A + B) = C.traceVector A + C.traceVector B :=
  funext fun w => Matrix.trace_add (A w) (B w)

theorem traceVector_smul (s : F) (A : C.unitary.R) :
    C.traceVector (s • A) = C.scalar s * C.traceVector A := by
  funext w
  change ∑ i, (s • A) w i i = C.scalar s w * ∑ i, A w i i
  simp only [C.smul_entry, Finset.mul_sum]

theorem traceVector_mul_comm (A B : C.unitary.R) :
    C.traceVector (A * B) = C.traceVector (B * A) :=
  funext fun w => Matrix.trace_mul_comm (A w) (B w)

/-- The scalar `s` with `scalar s = t + t̄`, where `t` is the trace vector. -/
def traceForm (A : C.unitary.R) : F :=
  Function.invFun C.scalar
    (C.traceVector A + C.unitary.coefficientConjugation (C.traceVector A))

theorem scalar_traceForm (A : C.unitary.R) :
    C.scalar (C.traceForm A) =
      C.traceVector A + C.unitary.coefficientConjugation (C.traceVector A) := by
  apply Function.invFun_eq
  apply (C.fixedCoefficients _).mp
  rw [map_add, show C.unitary.coefficientConjugation
      (C.unitary.coefficientConjugation (C.traceVector A)) = C.traceVector A from
    funext (C.unitary.c_involutive _), add_comm]

/-- The `F`-linear trace form `A ↦ scalar⁻¹(t + t̄)`. -/
def traceLinear : C.unitary.R →ₗ[F] F where
  toFun := C.traceForm
  map_add' A B := C.scalar_closedEmbedding.injective (by
    rw [map_add, C.scalar_traceForm, C.scalar_traceForm, C.scalar_traceForm, C.traceVector_add,
      map_add]
    abel)
  map_smul' s A := C.scalar_closedEmbedding.injective (by
    rw [RingHom.id_apply, smul_eq_mul, map_mul, C.scalar_traceForm, C.scalar_traceForm,
      C.traceVector_smul, map_mul, C.coefficientConjugation_scalar]
    ring)

theorem traceLinear_apply (A : C.unitary.R) : C.traceLinear A = C.traceForm A := rfl

theorem two_ne_zero_component [CharZero F] (w : C.unitary.W) : (2 : C.unitary.B w) ≠ 0 := by
  have hu : IsUnit (C.scalar 2) := (isUnit_iff_ne_zero.mpr two_ne_zero).map C.scalar
  have hw : IsUnit (C.scalar 2 w) := hu.map (Pi.evalRingHom _ w)
  have h2 : C.scalar 2 w = 2 := by rw [map_ofNat]; rfl
  rw [h2] at hw
  exact hw.ne_zero

open Classical in
/-- The trace form does not vanish on a matrix whose trace vector is a coordinate idempotent. -/
theorem traceLinear_ne_zero [CharZero F] {A : C.unitary.R} (w : C.unitary.W)
    (hA : C.traceVector A = Pi.single w 1) : C.traceLinear A ≠ 0 := by
  intro h0
  have hs : C.scalar (C.traceLinear A) = 0 := by rw [h0, map_zero]
  rw [traceLinear_apply, C.scalar_traceForm, hA] at hs
  set ε : C.M := Pi.single w 1
  have hσ : C.unitary.coefficientConjugation ε = -ε := eq_neg_of_add_eq_zero_right hs
  have hεε : ε * ε = ε := by
    change Pi.single w (1 : C.unitary.B w) * Pi.single w 1 = Pi.single w 1
    rw [← Pi.single_mul, mul_one]
  have hε : ε = -ε := by
    calc ε = ε * ε := hεε.symm
      _ = C.unitary.coefficientConjugation ε * C.unitary.coefficientConjugation ε := by
          rw [hσ, neg_mul_neg]
      _ = C.unitary.coefficientConjugation ε := by rw [← map_mul, hεε]
      _ = -ε := hσ
  have hw : (1 : C.unitary.B w) = -1 := by
    have := congrFun hε w
    simpa [ε] using this
  apply C.two_ne_zero_component w
  calc (2 : C.unitary.B w) = 1 + 1 := one_add_one_eq_two.symm
    _ = 0 := by
      nth_rewrite 2 [hw]
      exact add_neg_cancel 1

/-! ### Single-entry matrices -/

open Classical in
/-- The matrix with the single nonzero entry `b` at position `(i, j)` of the factor `w`. -/
def entryMatrix (w : C.unitary.W) (i j : Fin n) (b : C.unitary.B w) : C.unitary.R :=
  Pi.single w (Matrix.single i j b)

theorem entryMatrix_mem_supportSubmodule {S : C.unitary.W → Fin n → Fin n → Prop}
    {w : C.unitary.W} {i j : Fin n} (h : S w i j) (b : C.unitary.B w) :
    C.entryMatrix w i j b ∈ C.supportSubmodule S := by
  classical
  intro w' i' j' hn
  by_cases hw : w' = w
  · subst hw
    rw [entryMatrix, Pi.single_eq_same]
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun he => hn ?_
    rw [← he.1, ← he.2]
    exact h
  · rw [entryMatrix, Pi.single_eq_of_ne hw]
    rfl

theorem traceVector_mul_entryMatrix (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n)
    (b : C.unitary.B w) :
    C.traceVector (A * C.entryMatrix w i j b) = by
      classical exact Pi.single w (A w j i * b) := by
  classical
  funext w'
  by_cases hw : w' = w
  · subst hw
    change Matrix.trace (A w' * C.entryMatrix w' i j b w') = _
    rw [entryMatrix, Pi.single_eq_same, Matrix.trace_mul_single, Pi.single_eq_same,
      op_smul_eq_mul]
  · change Matrix.trace (A w' * C.entryMatrix w i j b w') = _
    rw [entryMatrix, Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw]
    rw [mul_zero, Matrix.trace_zero]

theorem traceVector_entryMatrix_mul (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n)
    (b : C.unitary.B w) :
    C.traceVector (C.entryMatrix w i j b * A) = by
      classical exact Pi.single w (b * A w j i) := by
  classical
  funext w'
  by_cases hw : w' = w
  · subst hw
    change Matrix.trace (C.entryMatrix w' i j b w' * A w') = _
    rw [entryMatrix, Pi.single_eq_same, Matrix.trace_single_mul, Pi.single_eq_same, smul_eq_mul]
  · change Matrix.trace (C.entryMatrix w i j b w' * A w') = _
    rw [entryMatrix, Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw]
    rw [zero_mul, Matrix.trace_zero]

variable (P : StandardLeviShape C.unitary)

/-! ### The trace pairing between lower and upper blocks -/

/-- The pairing `(A, B) ↦ τ(A B)` between strictly lower and strictly upper blocks. -/
def tracePairing : C.lowerBlocks P →ₗ[F] C.upperBlocks P 0 →ₗ[F] F :=
  ((LinearMap.mul F C.unitary.R).compr₂ C.traceLinear).domRestrict₁₂ _ _

theorem tracePairing_apply (A : C.lowerBlocks P) (B : C.upperBlocks P 0) :
    C.tracePairing P A B = C.traceLinear (A.val * B.val) := rfl

theorem tracePairing_left_nondegenerate [CharZero F] (A : C.lowerBlocks P)
    (hA : ∀ B, C.tracePairing P A B = 0) : A = 0 := by
  classical
  suffices h : ∀ w i j, A.val w i j = 0 by
    apply Subtype.ext
    funext w i j
    exact h w i j
  intro w i j
  by_contra hne
  have hlt : P.blockOf w j < P.blockOf w i := by
    by_contra hle
    exact hne (A.2 w i j hle)
  have hmem : C.entryMatrix w j i (A.val w i j)⁻¹ ∈ C.upperBlocks P 0 :=
    C.entryMatrix_mem_supportSubmodule (S := fun w i j =>
      (P.blockOf w i : ℕ) + 0 + 1 ≤ P.blockOf w j) (by rw [Fin.lt_def] at hlt; omega) _
  apply C.traceLinear_ne_zero w _ (hA ⟨_, hmem⟩)
  show C.traceVector (A.val * C.entryMatrix w j i (A.val w i j)⁻¹) = _
  rw [C.traceVector_mul_entryMatrix, mul_inv_cancel₀ hne]

theorem tracePairing_right_nondegenerate [CharZero F] (B : C.upperBlocks P 0)
    (hB : ∀ A, C.tracePairing P A B = 0) : B = 0 := by
  classical
  suffices h : ∀ w i j, B.val w i j = 0 by
    apply Subtype.ext
    funext w i j
    exact h w i j
  intro w i j
  by_contra hne
  have hlt : (P.blockOf w i : ℕ) + 0 + 1 ≤ P.blockOf w j := by
    by_contra hle
    exact hne (B.2 w i j hle)
  have hmem : C.entryMatrix w j i (B.val w i j)⁻¹ ∈ C.lowerBlocks P :=
    C.entryMatrix_mem_supportSubmodule (S := fun w i j => P.blockOf w j < P.blockOf w i)
      (by rw [Fin.lt_def]; omega) _
  apply C.traceLinear_ne_zero w _ (hB ⟨_, hmem⟩)
  show C.traceVector (C.entryMatrix w j i (B.val w i j)⁻¹ * B.val) = _
  rw [C.traceVector_entryMatrix_mul, inv_mul_cancel₀ hne]

/-- Conjugation by `g⁻¹` on the lower blocks is adjoint to conjugation by `g` on the upper
blocks for the trace pairing. -/
theorem tracePairing_conj (g : C.H) (A : C.lowerBlocks P) (B : C.upperBlocks P 0) :
    C.traceLinear (C.conjLinear g⁻¹ A.val * B.val) =
      C.traceLinear (A.val * C.conjLinear g B.val) := by
  rw [C.conjLinear_apply, C.conjLinear_apply, inv_inv, traceLinear_apply, traceLinear_apply]
  unfold traceForm
  congr 2
  · rw [show (g⁻¹).val * A.val * g.val * B.val = (g⁻¹).val * (A.val * g.val * B.val) by
        simp only [mul_assoc], C.traceVector_mul_comm]
    simp only [mul_assoc]
  · rw [show (g⁻¹).val * A.val * g.val * B.val = (g⁻¹).val * (A.val * g.val * B.val) by
        simp only [mul_assoc], C.traceVector_mul_comm]
    simp only [mul_assoc]

/-! ### The factorization -/

/-- The operator whose determinant defines `C.relativeDiscriminantAbs P`. -/
def discOperator (x : C.G) : C.unitary.R →ₗ[F] C.unitary.R :=
  LinearMap.id - (C.conjLinear (C.matrixUnit x)⁻¹).comp (C.offBlockProjection P)

theorem relativeDiscriminantAbs_eq [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (γ : C.standardLevi P) :
    C.relativeDiscriminantAbs P γ = Real.sqrt ((LocalFieldData.ofInstances F).normalizedAbs
      (LinearMap.det (C.discOperator P γ.val))) := rfl

theorem conjLinear_mem_skewLayer {x : C.G} (hx : x ∈ C.standardLevi P) (k : ℕ)
    {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P k) :
    C.conjLinear (C.matrixUnit x) Y ∈ C.skewLayer P k :=
  ⟨C.conjLinear_mem_blockSupport P (C.matrixUnit_mem_diagBlocks P hx)
      (C.matrixUnit_inv_mem_diagBlocks P hx) hY.1,
    C.mem_skewSubmodule.mpr (by
      rw [C.adjoint_conjLinear, C.mem_skewSubmodule.mp hY.2, map_neg])⟩

/-- Conjugation by a standard Levi element on a skew-adjoint layer. -/
def layerConj (x : C.standardLevi P) (k : ℕ) : C.skewLayer P k →ₗ[F] C.skewLayer P k :=
  (C.conjLinear (C.matrixUnit x.val)).restrict fun _ hY =>
    C.conjLinear_mem_skewLayer P x.property k hY

theorem layerConj_apply (x : C.standardLevi P) (k : ℕ) (Y : C.skewLayer P k) :
    (C.layerConj P x k Y : C.unitary.R) = C.conjLinear (C.matrixUnit x.val) Y := rfl

theorem conjLinear_coeffMatrix (g : C.H) (m : C.M) (Y : C.unitary.R) :
    C.conjLinear g (C.coeffMatrix m * Y) = C.coeffMatrix m * C.conjLinear g Y := by
  rw [C.conjLinear_apply, C.conjLinear_apply, ← mul_assoc, ← C.coeffMatrix_commute m]
  simp only [mul_assoc]

/-- The determinant of the relative discriminant operator of a standard Levi element. -/
theorem det_discOperator [CharZero F] [FiniteDimensional F C.unitary.R]
    (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) (x : C.standardLevi P) :
    LinearMap.det (C.discOperator P x.val) =
      (-1) ^ Module.finrank F (C.upperBlocks P 0) *
        ∏ k ∈ Finset.range n, (LinearMap.det (C.layerConj P x k) ^ 2 *
          LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ k) ^ 4) := by
  obtain ⟨e, he'⟩ := C.exists_skew_unit he
  have hginv : (C.matrixUnit x.val)⁻¹ = C.matrixUnit (x⁻¹ : C.standardLevi P).val := by
    rw [Subgroup.coe_inv, map_inv]
  let Ad := C.conjLinear (C.matrixUnit x.val)
  let Ad' := C.conjLinear (C.matrixUnit (x⁻¹ : C.standardLevi P).val)
  let S : C.unitary.R →ₗ[F] C.unitary.R := LinearMap.id - Ad'
  let S' : C.unitary.R →ₗ[F] C.unitary.R := LinearMap.id - Ad
  have hAdT : ∀ T, ∀ Y ∈ C.blockSupport P T, Ad Y ∈ C.blockSupport P T := fun _ _ hY =>
    C.conjLinear_mem_blockSupport P (C.matrixUnit_mem_diagBlocks P x.property)
      (C.matrixUnit_inv_mem_diagBlocks P x.property) hY
  have hAdT' : ∀ T, ∀ Y ∈ C.blockSupport P T, Ad' Y ∈ C.blockSupport P T := fun _ _ hY =>
    C.conjLinear_mem_blockSupport P (C.matrixUnit_mem_diagBlocks P (x⁻¹).property)
      (C.matrixUnit_inv_mem_diagBlocks P (x⁻¹).property) hY
  have hST : ∀ T, ∀ Y ∈ C.blockSupport P T, S Y ∈ C.blockSupport P T := fun T Y hY =>
    sub_mem hY (hAdT' T Y hY)
  have hST' : ∀ T, ∀ Y ∈ C.blockSupport P T, S' Y ∈ C.blockSupport P T := fun T Y hY =>
    sub_mem hY (hAdT T Y hY)
  have hSskew : ∀ k, ∀ Y ∈ C.skewLayer P k, S Y ∈ C.skewLayer P k := fun k Y hY =>
    sub_mem hY (C.conjLinear_mem_skewLayer P (x⁻¹).property k hY)
  have hAdskew : ∀ k, ∀ Y ∈ C.skewLayer P k, Ad Y ∈ C.skewLayer P k := fun k Y hY =>
    C.conjLinear_mem_skewLayer P x.property k hY
  -- the operator on the diagonal blocks and off the diagonal blocks
  let T := C.discOperator P x.val
  have hT : ∀ Y, T Y = Y - Ad' (C.offBlockProjection P Y) := by
    intro Y
    change Y - C.conjLinear (C.matrixUnit x.val)⁻¹ (C.offBlockProjection P Y) = _
    rw [hginv]
  have hTdiag : ∀ Y ∈ C.diagBlocks P, T Y = Y := by
    intro Y hY
    rw [hT, C.offBlockProjection_of_mem_diagBlocks P hY, map_zero, sub_zero]
  have hToff : ∀ Y ∈ C.blockSupport P (fun _ a b => a ≠ b), T Y = S Y := by
    intro Y hY
    rw [hT, C.offBlockProjection_of_mem_offBlocks P hY]
    rfl
  have hTd : ∀ Y ∈ C.diagBlocks P, T Y ∈ C.diagBlocks P := fun Y hY => by
    rw [hTdiag Y hY]; exact hY
  have hTu : ∀ Y ∈ C.upperBlocks P 0, T Y ∈ C.upperBlocks P 0 := fun Y hY => by
    rw [hToff Y (C.upperBlocks_le_offBlocks P hY)]; exact hST _ Y hY
  have hTl : ∀ Y ∈ C.lowerBlocks P, T Y ∈ C.lowerBlocks P := fun Y hY => by
    rw [hToff Y (C.lowerBlocks_le_offBlocks P hY)]; exact hST _ Y hY
  have hTO : ∀ Y ∈ C.upperBlocks P 0 ⊔ C.lowerBlocks P, T Y ∈ C.upperBlocks P 0 ⊔ C.lowerBlocks P := by
    intro Y hY
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hY
    rw [map_add]
    exact Submodule.add_mem_sup (hTu a ha) (hTl b hb)
  have hTall : ∀ Y ∈ C.diagBlocks P ⊔ (C.upperBlocks P 0 ⊔ C.lowerBlocks P),
      T Y ∈ C.diagBlocks P ⊔ (C.upperBlocks P 0 ⊔ C.lowerBlocks P) := by
    intro Y hY
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hY
    rw [map_add]
    exact Submodule.add_mem_sup (hTd a ha) (hTO b hb)
  have htop : ∀ Y ∈ (⊤ : Submodule F C.unitary.R), T Y ∈ (⊤ : Submodule F C.unitary.R) :=
    fun _ _ => trivial
  have hdiag_id : T.restrict hTd = LinearMap.id :=
    LinearMap.ext fun Y => Subtype.ext (hTdiag Y Y.2)
  have hSu := hST (fun _ a b => (a : ℕ) + 0 + 1 ≤ b)
  have hSl := hST (fun _ a b => b < a)
  have hS'u := hST' (fun _ a b => (a : ℕ) + 0 + 1 ≤ b)
  have hAdu := hAdT (fun _ a b => (a : ℕ) + 0 + 1 ≤ b)
  have hupper : T.restrict hTu = S.restrict hSu :=
    LinearMap.ext fun Y => Subtype.ext (hToff Y (C.upperBlocks_le_offBlocks P Y.2))
  have hlower : T.restrict hTl = S.restrict hSl :=
    LinearMap.ext fun Y => Subtype.ext (hToff Y (C.lowerBlocks_le_offBlocks P Y.2))
  -- splitting into diagonal, upper and lower blocks
  have h1 : LinearMap.det T = LinearMap.det (S.restrict hSu) * LinearMap.det (S.restrict hSl) := by
    rw [← det_restrict_top T htop,
      det_restrict_congr T (C.diagBlocks_sup_offBlocks P).symm htop hTall,
      det_restrict_sup T (C.disjoint_diagBlocks_offBlocks P) hTd hTO hTall,
      det_restrict_sup T (C.disjoint_upperBlocks_lowerBlocks P) hTu hTl hTO,
      hdiag_id, LinearMap.det_id, one_mul, hupper, hlower]
  -- the trace pairing exchanges the lower and upper blocks
  have h2 : LinearMap.det (S.restrict hSl) = LinearMap.det (S'.restrict hS'u) := by
    refine det_eq_of_pairing (C.tracePairing P) (C.tracePairing_left_nondegenerate P)
      (C.tracePairing_right_nondegenerate P) _ _ fun A B => ?_
    rw [C.tracePairing_apply, C.tracePairing_apply]
    change C.traceLinear ((A.val - Ad' A.val) * B.val) =
      C.traceLinear (A.val * (B.val - Ad B.val))
    rw [sub_mul, mul_sub, map_sub, map_sub]
    congr 1
    change C.traceLinear (C.conjLinear (C.matrixUnit (x⁻¹ : C.standardLevi P).val) A.val * B.val) =
      C.traceLinear (A.val * C.conjLinear (C.matrixUnit x.val) B.val)
    rw [← hginv]
    exact C.tracePairing_conj P _ A B
  -- `1 - Ad x = -Ad x ∘ (1 - Ad x⁻¹)` on the upper blocks
  have h3 : S'.restrict hS'u = (-1 : F) • ((Ad.restrict hAdu).comp (S.restrict hSu)) := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    change Y.val - Ad Y.val = (-1 : F) • Ad (Y.val - Ad' Y.val)
    have hAA : Ad (Ad' Y.val) = Y.val := by
      change C.conjLinear (C.matrixUnit x.val)
        (C.conjLinear (C.matrixUnit (x⁻¹ : C.standardLevi P).val) Y.val) = Y.val
      rw [← hginv, C.conjLinear_apply, C.conjLinear_apply, inv_inv]
      simp only [mul_assoc, Units.mul_inv, mul_one]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [map_sub, hAA, neg_one_smul, neg_sub]
  -- products over the layers
  have hcommAd : ∀ Y, Ad (C.coeffMatrix e * Y) = C.coeffMatrix e * Ad Y :=
    C.conjLinear_coeffMatrix _ e
  have hcommS : ∀ Y, S (C.coeffMatrix e * Y) = C.coeffMatrix e * S Y := by
    intro Y
    change C.coeffMatrix e * Y - Ad' (C.coeffMatrix e * Y) =
      C.coeffMatrix e * (Y - Ad' Y)
    rw [C.conjLinear_coeffMatrix, mul_sub]
  have hlayerAd : ∀ k, LinearMap.det (Ad.restrict (hAdT _ · ·) : C.layerBlocks P k →ₗ[F] _) =
      LinearMap.det (C.layerConj P x k) ^ 2 := fun k =>
    C.det_restrict_layerBlocks P e he' k Ad hcommAd (hAdskew k) _
  have hlayerS : ∀ k, LinearMap.det (S.restrict (hST _ · ·) : C.layerBlocks P k →ₗ[F] _) =
      LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ k) ^ 2 := by
    intro k
    rw [C.det_restrict_layerBlocks P e he' k S hcommS (hSskew k)]
    congr 2
  have hAdU : LinearMap.det (Ad.restrict hAdu) =
      ∏ k ∈ Finset.range n, LinearMap.det (C.layerConj P x k) ^ 2 := by
    rw [Finset.range_eq_Ico, ← Finset.prod_congr rfl fun k _ => hlayerAd k]
    exact C.det_restrict_upperBlocks P Ad (fun k => hAdT _) (fun k => hAdT _) 0
  have hSU : LinearMap.det (S.restrict hSu) =
      ∏ k ∈ Finset.range n, LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ k) ^ 2 := by
    rw [Finset.range_eq_Ico, ← Finset.prod_congr rfl fun k _ => hlayerS k]
    exact C.det_restrict_upperBlocks P S (fun k => hST _) (fun k => hST _) 0
  change LinearMap.det T = _
  rw [h1, h2, h3, LinearMap.det_smul, LinearMap.det_comp, hAdU, hSU, Finset.prod_mul_distrib]
  simp only [Finset.prod_pow]
  ring

end SimilitudeModel

end Langlands.BaseChange.Unitary
