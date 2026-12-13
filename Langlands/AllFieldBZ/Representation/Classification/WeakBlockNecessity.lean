import Langlands.AllFieldBZ.Group.GL.CentralQuotientTopologyProof
import Langlands.AllFieldBZ.Representation.Classification.WeakBlockCell
import Langlands.AllFieldBZ.Representation.Classification.TemperedExponentCriterion
import Langlands.AllFieldBZ.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.Exponents.JacquetEigenvectorProof
import Langlands.Representation.Jacquet.StablePairingProof
import Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound

/-! # Testing weak Jacquet exponents by individual central quotient cells -/
noncomputable section
namespace Langlands.AllFieldBZ.WeakBlock
open MeasureTheory Langlands.GeneralLinear Langlands.Jacquet Filter Topology
open scoped NNReal ENNReal
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}
  (B : GeneralLinear.BlockShape n) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)

theorem weak_iff (a : Fin B.length → F.Carrierˣ) :
    B.IsWeaklyContracting_allFieldBZ T a ↔ Monotone (fun i => T.normalizedAbs (a i : F.Carrier)) := by
  have h (i j : Fin B.length) : (((B.blockScalarRatio_allFieldBZ T i j a : ℝ≥0) : ℝ) ≤ 1) ↔
      T.normalizedAbs (a i : F.Carrier) ≤ T.normalizedAbs (a j : F.Carrier) := by
    rw [BlockShape.blockScalarRatio_apply_allFieldBZ, map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv, T.normalizedAbsUnits_coe,
      T.normalizedAbsUnits_coe, ← div_eq_mul_inv, div_le_one (T.normalizedAbs_pos (a j).ne_zero)]
  exact ⟨fun ha i j hij => hij.eq_or_lt.elim (fun e => by rw [e])
    (fun hlt => (h i j).mp (ha i j hlt)), fun ha i j hij => (h i j).mpr (ha hij.le)⟩

/-- A fixed lift of a single Jacquet eigenvector gives a smooth coefficient by averaging
an arbitrary separating functional on the quotient. -/
theorem eigen_test (χ : (Fin B.length → F.Carrierˣ) →* ℂˣ)
    (hχ : IsGeneralizedEigencharacter ((T.normalizedJacquet B ρ).comp
      (B.blockScalarLevi F.Carrier)) χ) (a : Fin B.length → F.Carrierˣ)
    (ha : B.IsWeaklyContracting_allFieldBZ T a) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    IsSmooth ρ → ∃ K : OpenSubgroup (GeneralLinear n F.Carrier),
      IsCompact (K : Set (GeneralLinear n F.Carrier)) ∧ B.HasBlockIwahoriFactorization_allFieldBZ T K ∧
      ∃ (ℓ : SmoothDual ρ) (x : V), (ℓ : Module.Dual ℂ V) x ≠ 0 ∧
        (∀ k ∈ K, ρ k x = x) ∧ (∀ k ∈ K, ∀ y, (ℓ : Module.Dual ℂ V) (ρ k y) = (ℓ : Module.Dual ℂ V) y) ∧
        ∀ m : ℕ, (ℓ : Module.Dual ℂ V) (ρ (B.blockScalar F.Carrier (a ^ m)) x) =
          ((Real.sqrt ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) : ℂ) *
            (χ a : ℂ)) ^ m * (ℓ : Module.Dual ℂ V) x := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hρ
  let π := (T.normalizedJacquet B ρ).comp (B.blockScalarLevi F.Carrier)
  obtain ⟨k, y, hy, hk⟩ := (isGeneralizedEigencharacter_iff π χ).mp hχ
  let N := π a - (χ a : ℂ) • 1
  have hN : ∀ w ∈ characterSpace π χ k, N w ∈ characterSpace π χ k := fun w hw =>
    Submodule.sub_mem _ (map_mem_characterSpace π χ k a hw) (Submodule.smul_mem _ _ hw)
  obtain ⟨w, -, hw, he⟩ := exists_mem_ker_of_pow_eq_zero N hN k
    (fun w h => (mem_characterSpace π χ k w).mp h a) ((mem_characterSpace π χ k y).mpr hk) hy
  have heig : π a w = (χ a : ℂ) • w := sub_eq_zero.mp he
  obtain ⟨x, rfl⟩ := B.jacquetMk_surjective ρ w
  let d := ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ)
  let lam := (Real.sqrt d : ℂ) * (χ a : ℂ)
  have hd : 0 < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  obtain ⟨U,hU⟩ := hρ x
  obtain ⟨K,hK,hKU,hf⟩ := B.blockIwahoriBasis_allFieldBZ T _ (U.isOpen.mem_nhds U.one_mem)
  have hx : ∀ k ∈ K, ρ k x = x := fun k h => hU ⟨k,hKU h⟩
  let v : fixedVectors ρ K.toSubgroup := ⟨x, fun k => hx _ k.property⟩
  let avg := Compact.averageMap ρ hρ K hK
  have hpow (m : ℕ) : B.jacquetMk ρ (avg (ρ (B.blockScalar F.Carrier (a ^ m)) x)) =
      lam ^ m • B.jacquetMk ρ x := by
    have ham : B.IsWeaklyContracting_allFieldBZ T (a ^ m) := by
      induction m with
      | zero => rw [pow_zero]; exact B.isWeaklyContracting_one_allFieldBZ T
      | succ m ih => rw [pow_succ]; exact BlockShape.IsWeaklyContracting_allFieldBZ.mul B T ih ha
    have hc : B.jacquetMk ρ (avg (ρ (B.blockScalar F.Carrier (a ^ m)) x)) =
        B.jacquetMk ρ (ρ (B.blockScalar F.Carrier (a ^ m)) x) := by
      apply (B.jacquetModuleEquiv ρ).injective
      exact Jacquet.blockCompressedAction_mk F T n B V ρ hρ K hK hf _ ham v
    rw [hc]
    have hp : π (a ^ m) (B.jacquetMk ρ x) = (χ a : ℂ) ^ m • B.jacquetMk ρ x := by
      clear ham hc
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, heig,
          smul_smul, pow_succ]
    change T.normalizedJacquet B ρ (B.blockScalarLevi F.Carrier (a ^ m)) _ = _ at hp
    rw [T.normalizedJacquet_mk_eq_inv_halfModulus, Units.smul_def, Units.val_inv_eq_inv_val,
      map_pow, map_pow, Units.val_pow_eq_pow_val, T.leviHalfModulus_apply, Real.coe_sqrt] at hp
    have h := (inv_smul_eq_iff₀ (pow_ne_zero m hs)).mp hp
    rw [smul_smul, ← mul_pow] at h
    rw [BlockShape.blockScalar, MonoidHom.comp_apply, map_pow]
    exact h
  obtain ⟨φ,hφ⟩ : ∃ φ : Module.Dual ℂ (B.JacquetModule ρ), φ (B.jacquetMk ρ x) ≠ 0 := by
    simpa using mt (Module.forall_dual_apply_eq_zero_iff ℂ (B.jacquetMk ρ x)).mp hw
  let ℓ : Module.Dual ℂ V := φ ∘ₗ B.jacquetMk ρ ∘ₗ avg
  have hi : ∀ k ∈ K, ∀ y, ℓ (ρ k y) = ℓ y := by
    intro k hk y
    change φ (B.jacquetMk ρ (avg (ρ k y))) = _
    rw [averageMap_apply_of_mem ρ hρ K hK hk]; rfl
  have hℓ : ℓ ∈ smoothVectors ρ.dual := by
    refine ⟨K, fun k => ?_⟩
    change ρ.dual k ℓ = ℓ
    ext y
    exact hi _ (K.inv_mem k.property) y
  have heqx : ℓ x = φ (B.jacquetMk ρ x) := by
    change φ (B.jacquetMk ρ (avg x)) = _
    rw [Compact.averageMap_id ρ hρ K hK x v.property]
  refine ⟨K,hK,hf,⟨ℓ,hℓ⟩,x,show ℓ x ≠ 0 from heqx.symm ▸ hφ,hx,hi,fun m => ?_⟩
  · change φ (B.jacquetMk ρ (avg _)) = lam ^ m * ℓ x
    rw [hpow, map_smul, smul_eq_mul, heqx]

private theorem power_test {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C I : ℝ, 0 < C ∧
      ∀ m : ℕ, ((Real.sqrt d * r) ^ (2 + ε) * d⁻¹) ^ m * C ≤ I) : r ≤ 1 := by
  have ht : Tendsto (fun ε : ℝ => (Real.sqrt d * r) ^ (2 + ε) * d⁻¹) (𝓝[>] 0)
      (𝓝 ((Real.sqrt d * r) ^ (2 + (0 : ℝ)) * d⁻¹)) := by
    apply ContinuousWithinAt.tendsto
    have hp : Real.sqrt d * r ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hd) hr).ne'
    fun_prop (disch := assumption)
  have he : (Real.sqrt d * r) ^ (2 + (0 : ℝ)) * d⁻¹ ≤ 1 := by
    apply le_of_tendsto ht
    filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with ε hε
    obtain ⟨C,I,hC,hI⟩ := h ε hε
    by_contra! hR
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (I / C) hR
    exact (hI m).not_gt ((div_lt_iff₀ hC).mp hm)
  rw [add_zero, Real.rpow_two, mul_pow, Real.sq_sqrt hd.le, mul_right_comm,
    mul_inv_cancel₀ hd.ne', one_mul] at he
  nlinarith

set_option maxHeartbeats 800000 in
theorem necessity :
    letI := T.topology
    let G := GeneralLinear n F.Carrier
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    (∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
      IsTemperedModCenter ρ μ) → Classification.WeakJacquetBounds T ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro G
  let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  let : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  intro htemp B χ _ hχ a hmono
  obtain ⟨μ,hμ⟩ := (glBlockCentralQuotientTopology F T n).1.2.2.2.2.1
  obtain ⟨hadm,c,hLp⟩ := htemp μ
  have ha := (weak_iff T B a).mpr hmono
  obtain ⟨K,hK,hf,ℓ,x,hℓx,hxK,hℓK,hcoef⟩ := eigen_test T B ρ χ hχ a ha hadm.1
  let d := ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ)
  let lam := (Real.sqrt d : ℂ) * (χ a : ℂ)
  have hd : 0 < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  let s := μ (QuotientGroup.mk '' (K : Set G))
  have hs0 : 0 < s := (QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos μ
    ⟨_, Set.mem_image_of_mem _ K.one_mem⟩
  have hs : s < ⊤ := (hK.image QuotientGroup.continuous_mk).measure_lt_top
  apply power_test hd (norm_pos_iff.mpr (Units.ne_zero _))
  intro ε hε
  have hr : 0 < 2 + ε := by linarith
  let f : G ⧸ Subgroup.center G → ℝ≥0∞ :=
    fun z => ‖c.coefficientNorm (ℓ : Module.Dual ℂ V) x z‖ₑ ^ (2 + ε)
  have hI : ∫⁻ z, f z ∂μ < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by simpa using hr) ENNReal.ofReal_ne_top (hLp ℓ x ε hε).eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hr.le] at h
  refine ⟨‖(ℓ : Module.Dual ℂ V) x‖ ^ (2 + ε) * s.toReal, (∫⁻ z, f z ∂μ).toReal,
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hℓx) _) (ENNReal.toReal_pos hs0.ne' hs.ne), ?_⟩
  intro m
  have ham : B.IsWeaklyContracting_allFieldBZ T (a ^ m) := by
    induction m with
    | zero => rw [pow_zero]; exact B.isWeaklyContracting_one_allFieldBZ T
    | succ m ih => rw [pow_succ]; exact BlockShape.IsWeaklyContracting_allFieldBZ.mul B T ih ha
  let g := B.blockScalar F.Carrier (a ^ m)
  let A := centralCell K g
  let b := ‖lam ^ m * (ℓ : Module.Dual ℂ V) x‖ₑ ^ (2 + ε)
  have hbound : b * μ A ≤ ∫⁻ z, f z ∂μ := by
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' (isOpen_centralCell K g).measurableSet ?_)
      (setLIntegral_le_lintegral A f)
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨u,hu,k,hk,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    have hcell : matrixCoefficient ρ (ℓ : Module.Dual ℂ V) x (u * g * k) =
        lam ^ m * (ℓ : Module.Dual ℂ V) x := by
      change (ℓ : Module.Dual ℂ V) (ρ (u * g * k) x) = _
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hxK k hk, hℓK u hu]
      exact hcoef m
    dsimp only [f]
    rw [UnitaryCentralCharacter.coefficientNorm_mk, hcell, enorm_norm]
  have hv : μ A = ENNReal.ofReal ((d ^ m)⁻¹) * s := by
    have hv := volume T B _ ham hK hf μ
    rw [map_pow (B.blockScalarLevi F.Carrier), map_pow (T.leviModulus B), Units.val_pow_eq_pow_val, NNReal.coe_pow] at hv
    exact hv
  rw [hv] at hbound
  have h := ENNReal.toReal_mono hI.ne hbound
  dsimp only [b,lam] at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← ENNReal.toReal_rpow, toReal_enorm, norm_mul, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_pow_comm (by positivity), ← inv_pow] at h
  rw [mul_pow]
  convert h using 1
  ring

end Langlands.AllFieldBZ.WeakBlock
