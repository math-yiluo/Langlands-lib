import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner

/-! # Standard genuine intertwiners for the identity and for simple reflections -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation InversionRoot inversionCoordinates simpleReflection
  upperUnipotent)
open GeneralLinear.Iwasawa (torus diagonalUnits)
open GeneralLinear.PositiveSpherical (ExponentCharacter spherical intertwining weylAction rootValue
  transvectionUnit residueUnit simpleRootUnique lt_of_succ ne_of_succ)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-! ### The covered diagonal torus -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Elements of the covered diagonal torus lie over diagonal matrices. -/
theorem exists_projection_eq_diagonalUnits (b : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    ∃ t : Fin (m + 1) → Fˣ, projection σ b.val = diagonalUnits t := by
  obtain ⟨a, ha⟩ := b.property
  refine ⟨BlockShape.singletonLeviUnits F a, ?_⟩
  have h := BlockShape.leviEmbedding_singletonLevi_val (R := F) (BlockShape.singletonLeviUnits F a)
  rw [BlockShape.singletonLevi_singletonLeviUnits] at h
  rw [← ha]
  apply Units.ext
  rw [h, GeneralLinear.Iwasawa.diagonalUnits_val]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating a diagonal matrix by a permutation matrix permutes its entries. -/
theorem permutation_inv_conj_diagonalUnits (w : Equiv.Perm (Fin (m + 1))) (t : Fin (m + 1) → Fˣ) :
    (permutation (m + 1) F w)⁻¹ * diagonalUnits t * permutation (m + 1) F w =
      diagonalUnits (t ∘ w) := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.permutation_inv_conj_entry]
  change Matrix.diagonal (fun i => (t i : F)) (w i) (w j) =
    Matrix.diagonal (fun i => ((t ∘ w) i : F)) i j
  simp only [Matrix.diagonal_apply, w.injective.eq_iff]
  rfl

/-- The half modulus is trivial over the identity. -/
theorem kpTorusHalfModulus_of_mem_ker (c : leviPreimage (BlockShape.singletons (m + 1)) σ)
    (hc : c.val ∈ (projection σ).ker) : kpTorusHalfModulus σ D hn c = 1 := by
  apply Units.ext
  rw [kpTorusHalfModulus_val, kpTorusModulus_of_mem_ker hn c hc]
  simp

/-- The half modulus depends only on the projection. -/
theorem kpTorusHalfModulus_eq_of_projection_eq
    {l l' : leviPreimage (BlockShape.singletons (m + 1)) σ}
    (h : projection σ l.val = projection σ l'.val) :
    kpTorusHalfModulus σ D hn l = kpTorusHalfModulus σ D hn l' := by
  have hk : (l⁻¹ * l').val ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    change projection σ (l.val⁻¹ * l'.val) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hl : l' = l * (l⁻¹ * l') := by group
  rw [hl, map_mul, kpTorusHalfModulus_of_mem_ker hn _ hk, mul_one]

/-- The half modulus at `l` over `diag(t)` is the half modulus at `g⁻¹ l g` times the product of
`|t_a| / |t_b|` over the roots of `U ∩ w U⁻ w⁻¹`, for a lift `g` of `w`. -/
theorem kpTorusHalfModulus_eq_mul {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w)
    (l : leviPreimage (BlockShape.singletons (m + 1)) σ) (t : Fin (m + 1) → Fˣ)
    (ht : projection σ l.val = diagonalUnits t) :
    (kpTorusHalfModulus σ D hn l : ℝ≥0) =
      (kpTorusHalfModulus σ D hn (torusPermutationConj σ hg l) : ℝ≥0) *
        ((∏ c : InversionRoot w, (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.1) /
          (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.2) : ℝ≥0ˣ) : ℝ≥0) := by
  let l' := torusPermutationConj σ hg l
  have hl' : projection σ l'.val = diagonalUnits (t ∘ w) := by
    change projection σ (g⁻¹ * l.val * g) = _
    rw [map_mul, map_mul, map_inv, hg, ht]
    exact permutation_inv_conj_diagonalUnits w t
  have ht' : ((projection σ l.val : GeneralLinear (m + 1) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = Matrix.diagonal fun i => (t i : F) := by
    rw [ht]
    rfl
  have ht'' : ((projection σ l'.val : GeneralLinear (m + 1) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = Matrix.diagonal fun i => ((t ∘ w) i : F) := by
    rw [hl']
    rfl
  have hsplit := upperRootProduct_one_eq_mul (F := F) w t
  have hbal := GeneralLinear.upperRootProduct_one_mul_comp F w t
  set IM := ∏ c : InversionRoot w, (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.1) /
    (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.2)
  set R1 := GeneralLinear.upperRootProduct F 1 t
  set R1w := GeneralLinear.upperRootProduct F 1 (t ∘ w)
  set Rw := GeneralLinear.upperRootProduct F w t
  have h2 : IM * R1w = Rw := by
    have h1 : Rw * (IM * R1w) = Rw * Rw := by
      rw [← mul_assoc, ← hsplit, hbal, sq]
    exact mul_left_cancel h1
  have hR : R1 = R1w * IM ^ 2 := by
    rw [sq, ← mul_assoc, mul_comm R1w IM, h2, hsplit]
  rw [kpTorusHalfModulus_val, kpTorusHalfModulus_val, kpTorusModulus_eq hn l t ht',
    kpTorusModulus_eq hn l' (t ∘ w) ht'']
  change NNReal.sqrt (R1 : ℝ≥0) = NNReal.sqrt (R1w : ℝ≥0) * (IM : ℝ≥0)
  rw [hR, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.sqrt_mul, NNReal.sqrt_sq]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Precomposition by the swap `s` of `k` and `k'` sends the coroot exponent `e_i - e_j` to
`e_{s(i)} - e_{s(j)}`. For `i = k` and `j = k'` this is the negative of `e_k - e_{k'}`. -/
theorem single_sub_single_comp_simpleReflection {k k' : Fin (m + 1)} (i j : Fin (m + 1)) :
    (fun a => (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) (simpleReflection k k' a)) =
      Pi.single (simpleReflection k k' i) 1 - Pi.single (simpleReflection k k' j) 1 := by
  funext a
  simp only [Pi.sub_apply, Pi.single_apply, simpleReflection, Equiv.swap_apply_eq_iff]

/-- The normalized absolute value of a unit is its residue absolute value. -/
theorem normalizedAbsUnits_val (x : Fˣ) :
    ((LocalFieldData.ofInstances F).normalizedAbsUnits x : ℝ≥0) =
      BaseChange.residueAbsoluteNNReal F (x : F) := by
  apply NNReal.eq
  rw [LocalFieldData.normalizedAbsUnits_coe,
    BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
  rfl

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- At a lift of the diagonal coroot of an adjacent root evaluated at an element of order one,
the half modulus is `q⁻¹`. -/
theorem kpTorusHalfModulus_torusLift_simple {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    (kpTorusHalfModulus σ D hn (torusLift σ π (Pi.single k 1 - Pi.single k' 1)) : ℝ≥0) *
      (residueUnit F : ℝ≥0) = 1 := by
  let lam : Fin (m + 1) → ℤ := Pi.single k 1 - Pi.single k' 1
  let l := torusLift σ π lam
  obtain ⟨g₀, hg₀⟩ := projection_surjective σ (permutation (m + 1) F (simpleReflection k k'))
  let t : Fin (m + 1) → Fˣ := fun a => π ^ lam a
  have ht : projection σ l.val = diagonalUnits t := projection_torusLift π lam
  have h := kpTorusHalfModulus_eq_mul hn (D := D) hg₀ l t ht
  have hlam : ∀ a, lam (simpleReflection k k' a) = -lam a := by
    intro a
    simp only [lam, Pi.sub_apply, Pi.single_apply, simpleReflection, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hconj : projection σ (torusPermutationConj σ hg₀ l).val = projection σ (l⁻¹).val := by
    change projection σ (g₀⁻¹ * l.val * g₀) = projection σ (l.val)⁻¹
    rw [map_mul, map_mul, map_inv, map_inv, hg₀, ht, permutation_inv_conj_diagonalUnits]
    have hc : (t ∘ simpleReflection k k') = t⁻¹ := by
      funext a
      change π ^ lam (simpleReflection k k' a) = (π ^ lam a)⁻¹
      rw [hlam, zpow_neg]
    rw [hc, map_inv]
  rw [kpTorusHalfModulus_eq_of_projection_eq hn hconj, map_inv] at h
  have hk1 : lam k = 1 := by simp [lam, ne_of_succ hk]
  have hk2 : lam k' = -1 := by simp [lam, (ne_of_succ hk).symm]
  have hIM : (∏ c : InversionRoot (simpleReflection k k'),
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.1) /
        (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.2)) = (residueUnit F ^ 2)⁻¹ := by
    refine (prod_inversionRoot_normalizedAbsUnits hπ (simpleReflection k k') lam).trans ?_
    rw [GeneralLinear.PositiveSpherical.inversionModulus_simpleReflection hk]
    change residueUnit F ^ (lam k' - lam k) = _
    rw [hk1, hk2, show (-1 : ℤ) - 1 = -2 from by norm_num, zpow_neg, zpow_two, sq]
  rw [hIM] at h
  set x := kpTorusHalfModulus σ D hn l
  have h' : x = x⁻¹ * (residueUnit F ^ 2)⁻¹ := Units.ext (by rw [Units.val_mul]; exact h)
  have hy : (x * residueUnit F) ^ 2 = 1 := by
    calc (x * residueUnit F) ^ 2 = x * x * residueUnit F ^ 2 := by rw [mul_pow, sq x]
      _ = x * (x⁻¹ * (residueUnit F ^ 2)⁻¹) * residueUnit F ^ 2 := by rw [← h']
      _ = 1 := by group
  have hs := congrArg (fun z : ℝ≥0ˣ => NNReal.sqrt (z : ℝ≥0)) hy
  simp only [Units.val_pow_eq_pow_val, NNReal.sqrt_sq, Units.val_one, NNReal.sqrt_one] at hs
  rw [← Units.val_mul]
  exact hs

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The `n`-th power absolute value is trivial over the identity. -/
theorem powerAbs_of_mem_ker (c : leviPreimage (BlockShape.singletons (m + 1)) σ)
    (hc : c.val ∈ (projection σ).ker) : P.powerAbs hn c = 1 := by
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hc
  have h1 : P.torusPow c = 1 := Subtype.ext (Subtype.ext hk)
  apply Units.ext
  rw [powerAbs_val, h1]
  simp

/-- The `n`-th power absolute value depends only on the projection. -/
theorem powerAbs_eq_of_projection_eq {l l' : leviPreimage (BlockShape.singletons (m + 1)) σ}
    (h : projection σ l.val = projection σ l'.val) : P.powerAbs hn l = P.powerAbs hn l' := by
  have hk : (l⁻¹ * l').val ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    change projection σ (l.val⁻¹ * l'.val) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hl : l' = l * (l⁻¹ * l') := by group
  rw [hl, map_mul, P.powerAbs_of_mem_ker hn _ hk, mul_one]

theorem exponentCharacter_ofAdd (π : Fˣ) (lam : Fin (m + 1) → ℤ) :
    P.exponentCharacter hn π (Multiplicative.ofAdd lam) = P.absCharacter hn (torusLift σ π lam) :=
  rfl

include hk in
/-- The root value of the exponent character at an adjacent root is the `n`-th power absolute
value at the lift of the diagonal coroot. -/
theorem rootValue_exponentCharacter_simple {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    rootValue F (P.exponentCharacter hn π) k k' =
      P.powerAbs hn (torusLift σ π (Pi.single k 1 - Pi.single k' 1)) := by
  have hq := kpTorusHalfModulus_torusLift_simple hn (D := D) hk hπ
  have hkk : ((k'.val : ℤ) - (k.val : ℤ)) = 1 := by omega
  rw [GeneralLinear.PositiveSpherical.rootValue, hkk, zpow_one, P.exponentCharacter_ofAdd hn,
    absCharacter_apply]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mul_comm (kpTorusHalfModulus σ D hn _ : ℝ≥0), mul_assoc, hq,
    mul_one]

end KPPrincipalSeriesCharacter

/-! ### Lifts of elementary matrices -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
variable (σ) in
/-- The canonical lift of the elementary matrix `1 + c E_{k k'}`. -/
def kpTransvectionLift (c : F) : σ.Extension :=
  kpUpperUnipotentLift σ hn ⟨transvectionUnit k k' (ne_of_succ hk) c,
    GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) c⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpTransvectionLift (c : F) :
    projection σ (kpTransvectionLift σ hn hk c) = transvectionUnit k k' (ne_of_succ hk) c :=
  projection_kpUpperUnipotentLift σ hn _

/-- For a simple reflection, the inversion coordinate lift is the lift of an elementary matrix. -/
theorem kpInversionLift_simpleReflection (X : InversionRoot (simpleReflection k k') → F) :
    kpInversionLift σ hn (simpleReflection k k') X =
      kpTransvectionLift σ hn hk (X (simpleRootUnique hk).default) := by
  rw [kpInversionLift, kpTransvectionLift]
  exact congrArg (kpUpperUnipotentLift σ hn)
    (Subtype.ext (GeneralLinear.PositiveSpherical.inversionCoordinates_symm_simpleReflection hk X))

variable (D) in
theorem continuous_kpTransvectionLift :
    letI := D.topology
    Continuous (kpTransvectionLift σ hn hk) := by
  let : TopologicalSpace σ.Extension := D.topology
  have he : kpTransvectionLift σ hn hk =
      fun c => kpInversionLift σ hn (simpleReflection k k') (fun _ => c) :=
    funext fun c => (kpInversionLift_simpleReflection hn hk (fun _ => c)).symm
  rw [he]
  exact (continuous_kpInversionLift D hn _).comp (continuous_pi fun _ => continuous_id)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating the canonical lift of an upper unipotent matrix whose conjugate is upper
unipotent. -/
theorem conj_kpUpperUnipotentLift (x : σ.Extension) (u : upperUnipotent (m + 1) F)
    (hu : projection σ x * u.val * (projection σ x)⁻¹ ∈ upperUnipotent (m + 1) F) :
    x * kpUpperUnipotentLift σ hn u * x⁻¹ = kpUpperUnipotentLift σ hn ⟨_, hu⟩ :=
  conj_glUpperUnipotentSplitting hn (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) x u hu

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Conjugating an elementary matrix by a diagonal matrix rescales its entry. -/
theorem diagonalUnits_inv_conj_transvectionUnit (t : Fin (m + 1) → Fˣ) (c : F) :
    (diagonalUnits t)⁻¹ * transvectionUnit k k' (ne_of_succ hk) c * diagonalUnits t =
      transvectionUnit k k' (ne_of_succ hk) ((t k : F)⁻¹ * (t k' : F) * c) := by
  have hinv : (diagonalUnits t)⁻¹ = diagonalUnits t⁻¹ := (map_inv diagonalUnits t).symm
  apply Units.ext
  ext i j
  rw [hinv, GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply]
  change ((t⁻¹ i : Fˣ) : F) * Matrix.transvection k k' c i j * (t j : F) =
    Matrix.transvection k k' ((t k : F)⁻¹ * (t k' : F) * c) i j
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Pi.inv_apply, Units.val_inv_eq_inv_val]
  by_cases h2 : k = i ∧ k' = j
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [ne_of_succ hk, and_self, ↓reduceIte, zero_add]
    ring
  · by_cases h1 : i = j
    · subst h1
      simp only [h2, ↓reduceIte, add_zero, mul_one]
      field_simp
    · simp only [h2, h1, ↓reduceIte, add_zero, mul_zero, zero_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating the lift of an elementary matrix by an element of the covered diagonal torus. -/
theorem inv_mul_kpTransvectionLift_mul {b : σ.Extension} {t : Fin (m + 1) → Fˣ}
    (ht : projection σ b = diagonalUnits t) (c : F) :
    b⁻¹ * kpTransvectionLift σ hn hk c * b =
      kpTransvectionLift σ hn hk ((t k : F)⁻¹ * (t k' : F) * c) := by
  have hx : projection σ b⁻¹ * (transvectionUnit k k' (ne_of_succ hk) c) *
      (projection σ b⁻¹)⁻¹ ∈ upperUnipotent (m + 1) F := by
    rw [map_inv, inv_inv, ht, diagonalUnits_inv_conj_transvectionUnit hk]
    exact GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _
  have h := conj_kpUpperUnipotentLift hn b⁻¹ ⟨_, GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) c⟩ hx
  rw [inv_inv] at h
  change b⁻¹ * kpUpperUnipotentLift σ hn _ * b = _
  rw [h, kpTransvectionLift]
  refine congrArg (kpUpperUnipotentLift σ hn) (Subtype.ext ?_)
  change projection σ b⁻¹ * (transvectionUnit k k' (ne_of_succ hk) c) * (projection σ b⁻¹)⁻¹ = _
  rw [map_inv, inv_inv, ht, diagonalUnits_inv_conj_transvectionUnit hk]

end Local

/-! ### Scaling of additive Haar measure -/

/-- Additive Haar measure scales by the inverse absolute value under multiplication, for Bochner
integrals. -/
theorem integral_mul_left_scaling {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    [μF.IsAddHaarMeasure] (φ : F → ℂ) {d : F} (hd : d ≠ 0) :
    ∫ c, φ (d * c) ∂μF =
      ((((BaseChange.residueAbsoluteNNReal F d)⁻¹ : ℝ≥0) : ℝ) : ℂ) * ∫ c, φ c ∂μF := by
  have h := integral_map_equiv (μ := μF) (MeasurableEquiv.mulLeft₀ d hd) φ
  have hm : μF.map (MeasurableEquiv.mulLeft₀ d hd) =
      ((BaseChange.residueAbsoluteNNReal F d)⁻¹ : ℝ≥0) • μF :=
    BaseChange.map_mul_residueAbsolute F μF d hd
  rw [hm, integral_smul_nnreal_measure] at h
  calc ∫ c, φ (d * c) ∂μF = ∫ c, φ (MeasurableEquiv.mulLeft₀ d hd c) ∂μF := rfl
    _ = _ := by rw [← h, NNReal.smul_def, Complex.real_smul]

/-! ### The integral of a simple reflection -/

section Simple

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

/-- The scalar integral `x ↦ ∫ S_f(g⁻¹ (1 + c E_{k k'})~ x) dc` of a lift `g` of a simple
reflection. -/
def simpleScalar (g : σ.Extension) (μF : @Measure F (borel F))
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) : ℂ :=
  ∫ c, P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x) ∂μF

variable {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)

include hg hF in
/-- The scalar integral of a simple reflection is left invariant under the lifted upper
unipotent group. -/
theorem simpleScalar_unipotent_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn) (y : σ.Extension) :
    P.simpleScalar hn hk g μF f (u * y) = P.simpleScalar hn hk g μF f y := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  have hv : projection σ u ∈ upperUnipotent (m + 1) F :=
    kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hu
  have hu' : kpUpperUnipotentLift σ hn ⟨projection σ u, hv⟩ = u :=
    kpUpperUnipotentLift_projection σ D hn hu hv
  have hT : ∀ d : F, transvectionUnit k k' (ne_of_succ hk) d ∈ upperUnipotent (m + 1) F :=
    fun d => GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) d
  have hpt : ∀ c : F, P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * (u * y)) =
      P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk ((projection σ u) k k' + c) * y) := by
    intro c
    let N := transvectionUnit k k' (ne_of_succ hk) c * projection σ u *
      (transvectionUnit k k' (ne_of_succ hk) ((projection σ u) k k' + c))⁻¹
    have hN : N ∈ upperUnipotent (m + 1) F := mul_mem (mul_mem (hT c) hv) (inv_mem (hT _))
    have hconj : (permutation (m + 1) F (simpleReflection k k'))⁻¹ * N *
        permutation (m + 1) F (simpleReflection k k') ∈ upperUnipotent (m + 1) F :=
      GeneralLinear.PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry hk hN
        (GeneralLinear.PositiveSpherical.transvection_conj_entry hk hv c)
    have hfac : kpTransvectionLift σ hn hk c * u = kpUpperUnipotentLift σ hn ⟨N, hN⟩ *
        kpTransvectionLift σ hn hk ((projection σ u) k k' + c) := by
      conv_lhs => rw [← hu']
      rw [kpTransvectionLift, kpTransvectionLift, ← map_mul, ← map_mul]
      refine congrArg (kpUpperUnipotentLift σ hn) (Subtype.ext ?_)
      change transvectionUnit k k' (ne_of_succ hk) c * projection σ u =
        N * transvectionUnit k k' (ne_of_succ hk) ((projection σ u) k k' + c)
      simp only [N]
      group
    have hx : projection σ g⁻¹ * N * (projection σ g⁻¹)⁻¹ ∈ upperUnipotent (m + 1) F := by
      rw [map_inv, inv_inv, hg]
      exact hconj
    have hc := conj_kpUpperUnipotentLift hn g⁻¹ ⟨N, hN⟩ hx
    rw [inv_inv] at hc
    have hmem := kpUpperUnipotentLift_mem σ D hn ⟨_, hx⟩
    have hsplit : g⁻¹ * kpTransvectionLift σ hn hk c * (u * y) =
        (g⁻¹ * kpUpperUnipotentLift σ hn ⟨N, hN⟩ * g) *
          (g⁻¹ * kpTransvectionLift σ hn hk ((projection σ u) k k' + c) * y) := by
      rw [show g⁻¹ * kpTransvectionLift σ hn hk c * (u * y) =
        g⁻¹ * (kpTransvectionLift σ hn hk c * u) * y by group, hfac]
      group
    rw [hsplit, hc]
    exact P.scalarValue_unipotent_mul hn f hmem _
  unfold simpleScalar
  simp only [hpt]
  exact integral_add_left_eq_self
    (fun c => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * y)) ((projection σ u) k k')

include hg hF in
/-- The scalar integral of a simple reflection is covariant under the inducing subgroup of the
Weyl pullback. -/
theorem simpleScalar_torus_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    (b : (P.weylTwist hg).subgroup) (y : σ.Extension) :
    P.simpleScalar hn hk g μF f
        (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
      (((kpTorusHalfModulus σ D hn b : ℝ≥0) : ℝ) : ℂ) * ((P.weylTwist hg).character b : ℂ) *
        P.simpleScalar hn hk g μF f y := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  obtain ⟨t, ht⟩ :=
    exists_projection_eq_diagonalUnits (b : leviPreimage (BlockShape.singletons (m + 1)) σ)
  let b' : P.subgroup := ⟨torusPermutationConj σ hg b, b.property⟩
  have hb' : ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) =
      g⁻¹ * ((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * g :=
    torusPermutationConj_apply_coe σ hg _
  have hd : ((t k : F))⁻¹ * (t k' : F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)
  have hpt : ∀ c : F, P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c *
      (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y)) =
      (((kpTorusHalfModulus σ D hn b' : ℝ≥0) : ℝ) : ℂ) * (P.character b' : ℂ) *
        P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk
          (((t k : F))⁻¹ * (t k' : F) * c) * y) := by
    intro c
    have h1 := inv_mul_kpTransvectionLift_mul hn hk ht c
    have h2 : g⁻¹ * kpTransvectionLift σ hn hk c *
        (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
        ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
          (g⁻¹ * kpTransvectionLift σ hn hk (((t k : F))⁻¹ * (t k' : F) * c) * y) := by
      rw [hb', ← h1]
      group
    rw [h2, P.scalarValue_mul hn f b']
  have hs := integral_mul_left_scaling μF
    (fun c => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * y)) hd
  beta_reduce at hs
  have hδ : (kpTorusHalfModulus σ D hn b : ℝ≥0) = (kpTorusHalfModulus σ D hn b' : ℝ≥0) *
      (BaseChange.residueAbsoluteNNReal F (((t k : F))⁻¹ * (t k' : F)))⁻¹ := by
    rw [kpTorusHalfModulus_eq_mul hn hg (b : leviPreimage (BlockShape.singletons (m + 1)) σ) t ht]
    congr 1
    let _ : Unique (InversionRoot (simpleReflection k k')) := simpleRootUnique hk
    rw [Fintype.prod_unique]
    change (((LocalFieldData.ofInstances F).normalizedAbsUnits (t k) /
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t k') : ℝ≥0ˣ) : ℝ≥0) = _
    rw [Units.val_div_eq_div_val, normalizedAbsUnits_val, normalizedAbsUnits_val, map_mul,
      map_inv₀, mul_inv, inv_inv, div_eq_mul_inv]
  have hχ : ((P.weylTwist hg).character b : ℂ) = (P.character b' : ℂ) := rfl
  unfold simpleScalar
  simp only [hpt]
  rw [integral_const_mul, hs, hχ, hδ, NNReal.coe_mul, Complex.ofReal_mul]
  ring

include hg hF in
/-- Under the root condition for the simple root, the scalar integrals converge absolutely. -/
theorem integrable_simpleScalar {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hroot : rootValue F (P.exponentCharacter hn π) k k' < 1)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    Integrable (fun c => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x)) μF := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨M, hM⟩ := P.exists_enorm_scalarValue_le hn hπ f
  have hc : Continuous (fun c => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x)) :=
    (P.continuous_scalarValue hn f).comp
      ((continuous_const.mul (continuous_kpTransvectionLift D hn hk)).mul continuous_const)
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  have hproj : ∀ c, projection σ (g⁻¹ * kpTransvectionLift σ hn hk c * x) =
      (permutation (m + 1) F (simpleReflection k k'))⁻¹ * transvectionUnit k k' (ne_of_succ hk) c *
        projection σ x := by
    intro c
    rw [map_mul, map_mul, map_inv, hg, projection_kpTransvectionLift]
  calc ∫⁻ c, ‖P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x)‖ₑ ∂μF
      ≤ ∫⁻ c, (M : ℝ≥0∞) * spherical hπ (P.exponentCharacter hn π)
          ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
            transvectionUnit k k' (ne_of_succ hk) c * projection σ x) ∂μF :=
        lintegral_mono fun c => (hM _).trans_eq (by rw [hproj])
    _ = (M : ℝ≥0∞) * intertwining μF (simpleReflection k k')
          (spherical hπ (P.exponentCharacter hn π)) (projection σ x) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          GeneralLinear.PositiveSpherical.intertwining_simpleReflection hk μF]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
        rw [GeneralLinear.PositiveSpherical.intertwining_simpleReflection_spherical hk hπ μF]
        exact ENNReal.mul_lt_top
          (GeneralLinear.PositiveSpherical.intertwining_simpleReflection_lt_top hk hπ μF hroot)
          (GeneralLinear.PositiveSpherical.spherical_ne_top hπ _ _).lt_top

include hg hF in
/-- Under the root condition for the simple root, the scalar integrals are the scalar values of
an intertwiner into the Weyl pullback. -/
theorem exists_simple_intertwiner {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hroot : rootValue F (P.exponentCharacter hn π) k k' < 1) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      ∀ f x, (P.weylTwist hg).scalarValue hn (I f) x = P.simpleScalar hn hk g μF f x := by
  let : TopologicalSpace σ.Extension := D.topology
  have hint := P.integrable_simpleScalar hn hk hg μF hF hπ hroot
  refine P.exists_intertwiner_of_scalar hn (P.weylTwist hg) (P.simpleScalar hn hk g μF)
    (fun f => ?_) (fun f f' => ?_) (fun a f => ?_) (fun y f x => ?_)
  · obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
    refine (P.weylTwist hg).exists_scalarValue_eq hn (P.simpleScalar hn hk g μF f)
      (fun u hu y => P.simpleScalar_unipotent_mul hn hk hg μF hF f hu y)
      (fun b y => P.simpleScalar_torus_mul hn hk hg μF hF f b y) K (fun k y => ?_)
    unfold simpleScalar
    congr 1
    funext c
    rw [← mul_assoc, hK]
  · funext x
    unfold simpleScalar
    rw [Pi.add_apply, ← integral_add (hint f x) (hint f' x)]
    rfl
  · funext x
    unfold simpleScalar
    rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    rfl
  · unfold simpleScalar
    change ∫ c, P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x * y) ∂μF = _
    simp only [mul_assoc]

include hk hg hF in
/-- The standard integral of a lift of a simple reflection, with the coordinate measure,
converges absolutely and is realized by an intertwiner under the root condition for the simple
root. -/
theorem exists_hasKPIntertwiningIntegral_simple {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hroot : rootValue F (P.exponentCharacter hn π) k k' < 1) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I := by
  obtain ⟨I, hI⟩ := P.exists_simple_intertwiner hn hk hg μF hF hπ hroot
  have hint := P.integrable_simpleScalar hn hk hg μF hF hπ hroot
  refine ⟨I, ?_⟩
  intro f x integrand
  let : MeasurableSpace F := borel F
  have hp : MeasurePreserving (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μF) μF := by
    let _ := simpleRootUnique hk
    convert measurePreserving_funUnique μF (InversionRoot (simpleReflection k k'))
  let φ : F → ℂ := fun c => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk c * x)
  have hfun : (fun X => integrand ⟨kpInversionLift σ hn (simpleReflection k k') X,
      kpInversionLift_mem hg X⟩) = φ ∘ (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _) := by
    funext X
    change P.scalarValue hn f (g⁻¹ * kpInversionLift σ hn (simpleReflection k k') X * x) =
      P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk (X (simpleRootUnique hk).default) * x)
    rw [kpInversionLift_simpleReflection hn hk X]
  refine ⟨(integrable_kpInversionMeasure_iff hg μF integrand).mpr ?_, ?_⟩
  · rw [hfun]
    exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hint f x)
  · rw [hI, integral_kpInversionMeasure hg μF integrand, hfun]
    exact (hp.integral_comp' φ).symm

end KPPrincipalSeriesCharacter

end Simple

/-! ### The identity -/

section Identity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- For a lift of the identity permutation the standard integral is evaluation at the inverse of
the central lift; it converges and is realized by an intertwiner. -/
theorem exists_hasKPIntertwiningIntegral_one {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F 1) (μF : @Measure F (borel F)) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I := by
  let : TopologicalSpace σ.Extension := D.topology
  have hker : g ∈ (projection σ).ker := by rw [MonoidHom.mem_ker, hg, map_one]
  have hcent : g⁻¹ ∈ Subgroup.center σ.Extension := inv_mem (σ.ker_projection_le_center hker)
  have hcomm : ∀ z : σ.Extension, g⁻¹ * z = z * g⁻¹ :=
    fun z => (Subgroup.mem_center_iff.mp hcent z).symm
  have hex : ∀ f : (P.principalSeries hn).obj, ∃ f' : ((P.weylTwist hg).principalSeries hn).obj,
      (P.weylTwist hg).scalarValue hn f' = fun x => P.scalarValue hn f (g⁻¹ * x) := by
    intro f
    obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
    refine (P.weylTwist hg).exists_scalarValue_eq hn _ (fun u hu y => ?_) (fun b y => ?_) K
      (fun k y => ?_)
    · rw [← mul_assoc, hcomm u, mul_assoc]
      exact P.scalarValue_unipotent_mul hn f hu _
    · let b' : P.subgroup := ⟨torusPermutationConj σ hg b, b.property⟩
      have hb' : ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) =
          g⁻¹ * ((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * g :=
        torusPermutationConj_apply_coe σ hg _
      have hbb : (b' : leviPreimage (BlockShape.singletons (m + 1)) σ) =
          (b : leviPreimage (BlockShape.singletons (m + 1)) σ) := by
        apply Subtype.ext
        rw [hb', hcomm, inv_mul_cancel_right]
      have hδ : kpTorusHalfModulus σ D hn (b' : leviPreimage (BlockShape.singletons (m + 1)) σ) =
          kpTorusHalfModulus σ D hn b := by rw [hbb]
      change P.scalarValue hn f (g⁻¹ *
          (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y)) =
        _ * (P.character b' : ℂ) * P.scalarValue hn f (g⁻¹ * y)
      have hsplit : g⁻¹ * (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
          y) = ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * (g⁻¹ * y) := by
        rw [hb']
        group
      rw [hsplit, P.scalarValue_mul hn f b', hδ]
    · rw [← mul_assoc]
      exact hK k _
  obtain ⟨I, hI⟩ := P.exists_intertwiner_of_scalar hn (P.weylTwist hg)
    (fun f x => P.scalarValue hn f (g⁻¹ * x)) hex (fun f f' => rfl) (fun a f => rfl)
    (fun y f x => by
      change P.scalarValue hn f (g⁻¹ * x * y) = P.scalarValue hn f (g⁻¹ * (x * y))
      rw [mul_assoc])
  refine ⟨I, ?_⟩
  intro f x integrand
  let : MeasurableSpace F := borel F
  have hlift : ∀ X, kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X = 1 := by
    intro X
    rw [kpInversionLift]
    exact (congrArg (kpUpperUnipotentLift σ hn)
      (Subtype.ext (GeneralLinear.PositiveSpherical.inversionCoordinates_symm_one X) :
        (_ : upperUnipotent (m + 1) F) = 1)).trans (map_one _)
  have hfun : (fun X => integrand ⟨kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X,
      kpInversionLift_mem hg X⟩) = fun _ => P.scalarValue hn f (g⁻¹ * x) := by
    funext X
    change P.scalarValue hn f (g⁻¹ * kpInversionLift σ hn 1 X * x) = _
    rw [hlift X, mul_one]
  refine ⟨(integrable_kpInversionMeasure_iff hg μF integrand).mpr ?_, ?_⟩
  · rw [hfun, Measure.pi_of_empty (x := isEmptyElim)]
    exact integrable_const _
  · rw [hI, integral_kpInversionMeasure hg μF integrand, hfun,
      Measure.pi_of_empty (x := isEmptyElim), integral_const]
    simp

end KPPrincipalSeriesCharacter

end Identity

end Langlands.KazhdanPatterson
