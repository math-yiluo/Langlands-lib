import Langlands.Representation.Exponents.StrictCartanCoefficientBoundProof

/-!
# Subexponential Cartan coefficient bounds from weak normalized Jacquet exponent bounds

For an admissible representation of `GL_n(F)` whose normalized Jacquet exponents satisfy the
weak bounds of the tempered exponent criterion, every smooth coefficient is bounded on the
normalized Cartan chamber by a constant times the positive half modulus times `R^(height - 1)`,
for every `R > 1`. The proof is that of `glStrictCartanCoefficientBound`, with the weak
eigenvalue bound in place of the strict one. See the paired Markdown.
-/

noncomputable section

open scoped BigOperators NNReal
open Filter Topology

namespace Langlands.WeakCartanBound

open GeneralLinear ProductLeviChamber StrictCartanBound

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The weak normalized generalized Jacquet exponent hypothesis: the right-hand side of the
tempered exponent criterion `GLTemperedExponentCriterionStatement`. -/
def WeakExponentHypothesis {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) : Prop :=
  ∀ (B : GeneralLinear.BlockShape n) (χ : (Fin B.length → F.Carrierˣ) →* ℂˣ),
    T.IsJacquetExponent B ρ χ →
    ∀ a : Fin B.length → F.Carrierˣ,
      Monotone (fun i => T.normalizedAbs (a i : F.Carrier)) →
      ‖(χ a : ℂ)‖ ≤ 1

/-- Every eigenvalue of compression by a strictly contracting block-scalar tuple is at most
the square root of the modulus of that tuple. -/
theorem norm_eigenvalue_le_sqrt_leviModulus {n : ℕ} {V : Type uV}
    [AddCommGroup V] [Module ℂ V] :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hadm : IsAdmissible ρ),
      WeakExponentHypothesis T ρ →
      ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier))
        (hK : IsCompact (K : Set (GeneralLinear n F.Carrier)))
        (B : BlockShape n), B.HasBlockIwahoriFactorization T K →
      ∀ a : Fin B.length → F.Carrierˣ, B.IsStrictlyContracting T a →
      ∀ (μ : ℂ) (x : fixedVectors ρ K.toSubgroup), x ≠ 0 →
        Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) x = μ • x →
        ‖μ‖ ≤ Real.sqrt ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm hexp K hK B hfac a hstrict μ x hx hμ
  classical
  have hδpos : 0 < ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hspos := Real.sqrt_pos.mpr hδpos
  by_cases hμ0 : μ = 0
  · rw [hμ0, norm_zero]
    exact hspos.le
  have hpow : ∀ r : ℕ,
      (Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) ^ r) x = μ ^ r • x := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Module.End.mul_apply, hμ, map_smul, ih, smul_smul, pow_succ, mul_comm]
  -- The image in the upper Jacquet quotient is nonzero.
  have hmk : Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V) ≠ 0 := by
    intro h0
    have hker : x ∈ LinearMap.ker (Jacquet.fixedJacquetMap ρ (B.unipotentSubgroup F.Carrier)
        (B.leviSubgroup F.Carrier) (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
        K.toSubgroup) := by
      rw [LinearMap.mem_ker]
      exact Subtype.ext h0
    rw [← Jacquet.blockPowerKernel_eq_jacquetKernel F T B V ρ hadm.1 K hK hfac a hstrict]
      at hker
    have hmono : Monotone (fun r : ℕ => LinearMap.ker
        (Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) ^ r)) := by
      intro r s hrs y hy
      rw [LinearMap.mem_ker] at hy ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [add_comm, pow_add, Module.End.mul_apply, hy, map_zero]
    obtain ⟨r, hr⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hker
    rw [LinearMap.mem_ker, hpow r] at hr
    exact hx ((smul_eq_zero.mp hr).resolve_left (pow_ne_zero r hμ0))
  -- Transfer to the parabolic Jacquet module.
  have hy0 : B.jacquetMk ρ (x : V) ≠ 0 := by
    intro h
    apply hmk
    have h' := congrArg (B.jacquetModuleEquiv ρ) h
    rwa [map_zero, B.jacquetModuleEquiv_mk] at h'
  have hcomp := Jacquet.blockCompressedAction_mk F T n B V ρ hadm.1 K hK hfac a
    hstrict.weak x
  have hmkρ : Jacquet.mk ρ (B.unipotentSubgroup F.Carrier)
      (ρ (B.blockScalar F.Carrier a) (x : V)) =
        μ • Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V) := by
    have h1 : Jacquet.action ρ (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
        (B.blockScalarInLevi F.Carrier a)
        (Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V)) =
        Jacquet.mk ρ (B.unipotentSubgroup F.Carrier)
          (ρ (B.blockScalar F.Carrier a) (x : V)) := rfl
    rw [← h1, ← hcomp, hμ, Submodule.coe_smul, map_smul]
  have hyeig : B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) (x : V)) =
      μ • B.jacquetMk ρ (x : V) := by
    apply (B.jacquetModuleEquiv ρ).injective
    rw [map_smul, B.jacquetModuleEquiv_mk, B.jacquetModuleEquiv_mk]
    exact hmkρ
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      c = (((NNReal.sqrt (T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) : ℂ))⁻¹ *
        μ := ⟨_, rfl⟩
  have hπa : T.splitCentreJacquet B ρ a (B.jacquetMk ρ (x : V)) = c • B.jacquetMk ρ (x : V) := by
    rw [T.splitCentreJacquet_mk]
    change _ • B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) (x : V)) = _
    rw [hyeig, smul_smul, hc]
  -- A finite-dimensional stable subspace containing the image.
  have hN := Parabolic.isAdmissible_normalizedJacquet F T B ρ hadm
  obtain ⟨L, hL⟩ := hN.1 (B.jacquetMk ρ (x : V))
  have : FiniteDimensional ℂ (fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup) := hN.2 L
  obtain ⟨E, hE⟩ : ∃ E : Submodule ℂ (B.JacquetModule ρ),
      E = fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup ⊓
        Module.End.eigenspace (T.splitCentreJacquet B ρ a) c := ⟨_, rfl⟩
  have hEst : ∀ b, ∀ w ∈ E, T.splitCentreJacquet B ρ b w ∈ E := by
    intro b w hw
    rw [hE] at hw ⊢
    obtain ⟨hwS, hwE⟩ := Submodule.mem_inf.mp hw
    refine Submodule.mem_inf.mpr
      ⟨Parabolic.splitCentreJacquet_mem_fixedVectors F T B ρ L.toSubgroup b hwS, ?_⟩
    rw [Module.End.mem_eigenspace_iff] at hwE ⊢
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hwE,
      map_smul]
  have hxE : B.jacquetMk ρ (x : V) ∈ E := by
    rw [hE]
    exact Submodule.mem_inf.mpr ⟨hL, (Module.End.mem_eigenspace_iff).mpr hπa⟩
  have : FiniteDimensional ℂ E := by
    rw [hE]
    exact Submodule.finiteDimensional_of_le inf_le_left
  have : Nontrivial E := ⟨⟨⟨_, hxE⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
  -- A common eigenvector and its character.
  let f : (Fin B.length → F.Carrierˣ) → Module.End ℂ E :=
    fun b => (T.splitCentreJacquet B ρ b).restrict (hEst b)
  have hfc : ∀ b b', Commute (f b) (f b') := by
    intro b b'
    refine LinearMap.ext fun w => Subtype.ext ?_
    change T.splitCentreJacquet B ρ b (T.splitCentreJacquet B ρ b' w) =
      T.splitCentreJacquet B ρ b' (T.splitCentreJacquet B ρ b w)
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  obtain ⟨w, hw0, hw⟩ := EndomorphismBound.exists_common_eigenvector f hfc
  have hw' : ∀ b, ∃ c' : ℂ, T.splitCentreJacquet B ρ b (w : B.JacquetModule ρ) =
      c' • (w : B.JacquetModule ρ) := by
    intro b
    obtain ⟨c', hc'⟩ := hw b
    exact ⟨c', congrArg Subtype.val hc'⟩
  have hwne : (w : B.JacquetModule ρ) ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨χ, hχ⟩ :=
    EndomorphismBound.exists_character_of_forall_eigen (T.splitCentreJacquet B ρ) hwne hw'
  -- The character has open kernel.
  have : IsModuleTopology (Padic p) F.Carrier := T.moduleTopology
  have : IsTopologicalRing F.Carrier := IsModuleTopology.isTopologicalRing (Padic p) F.Carrier
  have hzcont : Continuous (B.blockScalarLevi F.Carrier) :=
    continuous_pi fun j =>
      (GeneralLinear.scalarContinuous (n := B.size j)).continuous.comp (continuous_apply j)
  have hπsmooth : IsSmooth (T.splitCentreJacquet B ρ) :=
    isSmooth_comp (B.blockScalarLevi F.Carrier) hzcont (T.isSmooth_normalizedJacquet B hadm.1)
  obtain ⟨U, hU⟩ := hπsmooth (w : B.JacquetModule ρ)
  have hopen : IsOpen (χ.ker : Set (Fin B.length → F.Carrierˣ)) := by
    apply Subgroup.isOpen_mono (H₁ := U.toSubgroup) _ U.isOpen
    intro u hu
    change χ u = 1
    apply Units.ext
    apply smul_left_injective ℂ hwne
    change (χ u : ℂ) • (w : B.JacquetModule ρ) = (1 : ℂ) • (w : B.JacquetModule ρ)
    rw [← hχ, one_smul]
    exact hU ⟨u, hu⟩
  have hJexp : T.IsJacquetExponent B ρ χ :=
    ⟨hopen, isGeneralizedEigencharacter_of_eigenvector _ χ hwne hχ⟩
  -- The weak hypothesis bounds the eigencharacter.
  have hle := hexp B χ hJexp a (monotone_abs_of_isWeaklyContracting T B a hstrict.weak)
  have hwE : (w : B.JacquetModule ρ) ∈ fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup ⊓
      Module.End.eigenspace (T.splitCentreJacquet B ρ a) c := by
    have h := w.property
    subst hE
    exact h
  have hweig : T.splitCentreJacquet B ρ a (w : B.JacquetModule ρ) =
      c • (w : B.JacquetModule ρ) := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hwE).2
  have hχa : (χ a : ℂ) = c := by
    apply smul_left_injective ℂ hwne
    change (χ a : ℂ) • (w : B.JacquetModule ρ) = c • (w : B.JacquetModule ρ)
    rw [← hχ, hweig]
  rw [hχa, hc, norm_mul, norm_inv, Real.coe_sqrt, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hspos] at hle
  rwa [inv_mul_le_iff₀ hspos, mul_one] at hle

/-- Every eigenvalue of compression by a fundamental coweight is at most the square root of
its radial weight. -/
theorem norm_eigenvalue_fund_le {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V] :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hadm : IsAdmissible ρ),
      WeakExponentHypothesis T ρ →
      ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier))
        (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
        (∀ B : BlockShape n, B.HasBlockIwahoriFactorization T K) →
      ∀ (k : ℕ), 0 < k → k < n → ∀ (μ : ℂ) (x : fixedVectors ρ K.toSubgroup),
        x ≠ 0 →
        Jacquet.compressedAction ρ hadm.1 K hK
            (CartanQuotient.representative T (fund n k)) x = μ • x →
        ‖μ‖ ≤ Real.sqrt (CartanQuotient.delta T (fund n k)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm hexp K hK hfac k hk hkn μ x hx hμ
  rw [← twoBlock_blockScalar T n k hk hkn (twoBlock n k hk hkn) rfl] at hμ
  have h := norm_eigenvalue_le_sqrt_leviModulus T ρ hadm hexp K hK (twoBlock n k hk hkn)
    (hfac _) (twoScalars T) (twoBlock_isStrictlyContracting T n k hk hkn _ rfl) μ x hx hμ
  rwa [twoBlock_leviModulus T n k hk hkn _ rfl, ← delta_fund T n k hkn.le] at h

/-- For every `R > 1`, constants controlling all powers of the compressed fundamental
coweights by powers of `sqrt(delta) * R^(t + 1)`. -/
theorem exists_constants {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (hadm : IsAdmissible ρ), WeakExponentHypothesis T ρ →
      ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier))
        (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
        (∀ B : BlockShape n, B.HasBlockIwahoriFactorization T K) →
        ∀ [FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup)] {R : ℝ}, 1 < R →
        ∃ c : Fin (n - 1) → ℝ, (∀ t, 0 ≤ c t) ∧
          ∀ (t : Fin (n - 1)) (j : ℕ),
            EndomorphismBound.endNorm (Jacquet.compressedAction ρ hadm.1 K hK
                (CartanQuotient.representative T (fund n (t.val + 1))) ^ j) ≤
              c t * (Real.sqrt (CartanQuotient.delta T (fund n (t.val + 1))) *
                R ^ (t.val + 1)) ^ j := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hadm hexp K hK hfac _ R hR
  refine exists_pow_constants
    (fun t : Fin (n - 1) => Jacquet.compressedAction ρ hadm.1 K hK
      (CartanQuotient.representative T (fund n (t.val + 1))))
    (fun t => Real.sqrt (CartanQuotient.delta T (fund n (t.val + 1))))
    _ (fun t => Real.sqrt_nonneg _) (fun t => ?_) (fun t μ x hx hμ => ?_)
  · have hs := Real.sqrt_pos.mpr (CartanQuotient.delta_pos T (fund n (t.val + 1)))
    have hRpow : 1 < R ^ (t.val + 1) := one_lt_pow₀ hR (Nat.succ_ne_zero _)
    calc Real.sqrt (CartanQuotient.delta T (fund n (t.val + 1)))
        = Real.sqrt (CartanQuotient.delta T (fund n (t.val + 1))) * 1 := (mul_one _).symm
      _ < _ := mul_lt_mul_of_pos_left hRpow hs
  · have ht : t.val + 1 < n := by omega
    exact norm_eigenvalue_fund_le T ρ hadm hexp K hK hfac (t.val + 1) (Nat.succ_pos _) ht μ x hx hμ

/-- On the vectors fixed by one compact open subgroup with every block Iwahori
factorization, the compressions of the normalized Cartan representatives are bounded by a
constant times the half modulus times `R^(height - 1)`, for every `R > 1`. -/
theorem endNorm_compressedAction_le {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (hadm : IsAdmissible ρ), WeakExponentHypothesis T ρ →
      ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier))
        (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
        (∀ B : BlockShape n, B.HasBlockIwahoriFactorization T K) →
        ∀ [FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup)] {R : ℝ}, 1 < R →
        ∃ E₀ : ℝ, 0 ≤ E₀ ∧
          ∀ lam : Fin n → ℤ, CartanQuotient.Normalized lam →
            EndomorphismBound.endNorm
                (Jacquet.compressedAction ρ hadm.1 K hK (CartanQuotient.representative T lam)) ≤
              E₀ * (Real.sqrt (CartanQuotient.delta T lam) *
                Real.rpow R (CartanQuotient.height lam - 1)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hadm hexp K hK hfac _ R hR
  obtain ⟨c, hc0, hc⟩ := exists_constants T ρ hadm hexp K hK hfac hR
  have key := endNorm_sum_fund_le T ρ hadm.1 K hK (hfac _) c
    (fun t => Real.sqrt (CartanQuotient.delta T (fund n (t.val + 1))) * R ^ (t.val + 1)) hc
  refine ⟨EndomorphismBound.endNorm (Jacquet.compressedAction ρ hadm.1 K hK
      (CartanQuotient.representative T 0)) * ∏ t, c t,
    mul_nonneg (EndomorphismBound.endNorm_nonneg _) (Finset.prod_nonneg fun t _ => hc0 t), ?_⟩
  intro lam hlam
  have hbound := key (gap lam) Finset.univ
  rw [← normalized_eq_sum lam hlam] at hbound
  have hprod : ∏ t : Fin (n - 1), (c t * (Real.sqrt (CartanQuotient.delta T
        (fund n (t.val + 1))) * R ^ (t.val + 1)) ^ gap lam t) =
      (∏ t, c t) * (Real.sqrt (CartanQuotient.delta T lam) *
        Real.rpow R (CartanQuotient.height lam - 1)) := by
    rw [sqrt_delta_eq T lam hlam, rpow_height_eq lam hlam, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    rw [mul_pow]
  rw [hprod, ← mul_assoc] at hbound
  exact hbound

/-- **Subexponential Cartan coefficient bound.** For an admissible representation with the weak
exponent hypothesis, every smooth coefficient is bounded on the normalized Cartan chamber by a
constant times the positive half modulus times `R^(height - 1)`, for every `R > 1`, uniformly
in both factors from the standard integral subgroup. -/
theorem exists_coefficient_bound {n : ℕ} (hn : 0 < n) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    letI := T.topology
    IsAdmissible ρ → WeakExponentHypothesis T ρ →
    ∀ (v : V) (ℓ : SmoothDual ρ) {R : ℝ}, 1 < R →
      ∃ C : ℝ, 0 < C ∧
        ∀ lam : Fin n → ℤ, CartanQuotient.Normalized lam →
          ∀ k₁ ∈ CartanQuotient.maximalCompact T n,
            ∀ k₂ ∈ CartanQuotient.maximalCompact T n,
              ‖ℓ.1 (ρ (k₁ * CartanQuotient.representative T lam * k₂) v)‖ ≤
                C * Real.sqrt (CartanQuotient.delta T lam) *
                  Real.rpow R (CartanQuotient.height lam - 1) := by
  let := T.topology
  intro hadm hexp v ℓ R hR
  let := T.generalLinearTopologicalGroup n
  classical
  -- The standard integral subgroup and the finite orbits of `v` and `ℓ`.
  let K₀ : OpenSubgroup (GeneralLinear n F.Carrier) :=
    { toSubgroup := CartanQuotient.maximalCompact T n
      isOpen' := isOpen_maximalCompact T hn }
  have hK₀ : IsCompact (K₀ : Set (GeneralLinear n F.Carrier)) := isCompact_maximalCompact T hn
  let Ov := Compact.orbit (ρ.comp K₀.toSubgroup.subtype) v
  let Oℓ := Compact.orbit ((smoothContragredient ρ).comp K₀.toSubgroup.subtype) ℓ
  have : Finite Ov := Compact.finite_orbit_of_smooth ρ hadm.1 K₀ hK₀ v
  have : Finite Oℓ := Compact.finite_orbit_of_smooth (smoothContragredient ρ)
    (isSmooth_smoothContragredient ρ) K₀ hK₀ ℓ
  let : Fintype Ov := Fintype.ofFinite _
  let : Fintype Oℓ := Fintype.ofFinite _
  -- A compact open subgroup fixing all of them, with every block Iwahori factorization.
  choose Uv hUv using fun x : Ov => hadm.1 (x : V)
  choose Uℓ hUℓ using fun y : Oℓ => (y : SmoothDual ρ).property
  have hN : (⋂ x : Ov, (Uv x : Set (GeneralLinear n F.Carrier))) ∩
      (⋂ y : Oℓ, (Uℓ y : Set (GeneralLinear n F.Carrier))) ∈
        𝓝 (1 : GeneralLinear n F.Carrier) :=
    Filter.inter_mem (Filter.iInter_mem.mpr fun x => (Uv x).mem_nhds_one)
      (Filter.iInter_mem.mpr fun y => (Uℓ y).mem_nhds_one)
  obtain ⟨K, hK, hKN, hfac⟩ :=
    BlockShape.exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization T hN
  let W := fixedVectors ρ K.toSubgroup
  have : FiniteDimensional ℂ W := hadm.2 K
  have hxW : ∀ x : Ov, (x : V) ∈ W := fun x k =>
    hUv x ⟨k.val, Set.mem_iInter.mp (hKN k.property).1 x⟩
  have hyK : ∀ y : Oℓ, ((y : SmoothDual ρ) : Module.Dual ℂ V) ∈
      fixedVectors ρ.dual K.toSubgroup := fun y k =>
    hUℓ y ⟨k.val, Set.mem_iInter.mp (hKN k.property).2 y⟩
  obtain ⟨E₀, hE₀, hA⟩ := endNorm_compressedAction_le T ρ hadm hexp K hK hfac hR
  -- Constants for the finitely many translated vectors and functionals.
  choose Cp hCp0 hCp using fun xy : Ov × Oℓ =>
    EndomorphismBound.exists_apply_le_endNorm
      ((((xy.2 : Oℓ) : SmoothDual ρ) : Module.Dual ℂ V).comp W.subtype)
      (⟨(xy.1 : V), hxW xy.1⟩ : W)
  let M : ℝ := ∑ xy : Ov × Oℓ, Cp xy
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun xy _ => hCp0 xy
  refine ⟨M * E₀ + 1, by positivity, ?_⟩
  intro lam hlam k₁ hk₁ k₂ hk₂
  let x : Ov := ⟨ρ k₂ v, ⟨⟨k₂, hk₂⟩, rfl⟩⟩
  let y : Oℓ := ⟨smoothContragredient ρ k₁⁻¹ ℓ, ⟨⟨k₁⁻¹, inv_mem hk₁⟩, rfl⟩⟩
  have hcoef : ℓ.1 (ρ (k₁ * CartanQuotient.representative T lam * k₂) v) =
      ((((y : Oℓ) : SmoothDual ρ) : Module.Dual ℂ V).comp W.subtype)
        (Jacquet.compressedAction ρ hadm.1 K hK (CartanQuotient.representative T lam)
          (⟨(x : V), hxW x⟩ : W)) := by
    rw [smoothDual_apply_mul]
    exact dual_apply_eq_compressedAction ρ hadm.1 K hK _ (hyK y) _ ⟨(x : V), hxW x⟩
  have hX : 0 ≤ Real.sqrt (CartanQuotient.delta T lam) *
      Real.rpow R (CartanQuotient.height lam - 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hCxy : Cp (x, y) ≤ M :=
    Finset.single_le_sum (f := Cp) (fun xy _ => hCp0 xy) (Finset.mem_univ (x, y))
  have h1 := hCp (x, y)
    (Jacquet.compressedAction ρ hadm.1 K hK (CartanQuotient.representative T lam))
  have h2 := hA lam hlam
  have h3 : 0 ≤ EndomorphismBound.endNorm
      (Jacquet.compressedAction ρ hadm.1 K hK (CartanQuotient.representative T lam)) :=
    EndomorphismBound.endNorm_nonneg _
  rw [hcoef]
  calc _ ≤ Cp (x, y) * EndomorphismBound.endNorm
          (Jacquet.compressedAction ρ hadm.1 K hK (CartanQuotient.representative T lam)) := h1
    _ ≤ M * (E₀ * (Real.sqrt (CartanQuotient.delta T lam) *
          Real.rpow R (CartanQuotient.height lam - 1))) :=
        mul_le_mul hCxy h2 h3 hM0
    _ ≤ (M * E₀ + 1) * Real.sqrt (CartanQuotient.delta T lam) *
          Real.rpow R (CartanQuotient.height lam - 1) := by
        have hME : 0 ≤ M * E₀ := mul_nonneg hM0 hE₀
        nlinarith

end Langlands.WeakCartanBound
