import Langlands.Stabilization.Ordinary.Spectral.NormOneDetection
import Langlands.Global.AdelicCompactKernelAverage
import Langlands.Global.AdelicSmoothConvolutionApproximation
import Langlands.Global.AdelicArchimedeanFiniteWeights
import Langlands.Global.AdelicGroupPolish

/-! # Proof of detection by ordinary norm-one Hecke tests

`normOneDetection` proves `NormOneDetectionStatement`. A bump function supported where the
matrix coefficient of the distinguished unit vector has positive real part pairs nontrivially
with that coefficient on the norm-one group. Averaging the bump on both sides over the
archimedean compact subgroup, with weights whose translates span finite-dimensional spaces,
keeps the pairing nonzero and produces an ordinary Hecke test. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set Filter
open scoped CategoryTheory.MonObj CompactlySupported ContDiff Manifold Topology Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Ordinary.Spectral

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Global

namespace NormOneDetectionProof

/-! ## Pairings on a compact group -/

section CompactPairing

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (mK : Measure K) [IsFiniteMeasure mK]

omit [Group K] [IsTopologicalGroup K] in
/-- Pairing with a fixed continuous function is continuous for the uniform norm. -/
theorem continuous_integral_mul (Ψ : C(K, ℂ)) :
    Continuous fun a : C(K, ℂ) => ∫ k, a k * Ψ k ∂mK := by
  have hint (a : C(K, ℂ)) : Integrable (fun k => a k * Ψ k) mK :=
    (a.continuous.mul Ψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hK : 0 ≤ ‖Ψ‖ * mK.real univ := mul_nonneg (norm_nonneg _) measureReal_nonneg
  apply LipschitzWith.continuous (K := ⟨‖Ψ‖ * mK.real univ, hK⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a a'
  rw [dist_eq_norm, ← integral_sub (hint a) (hint a'), dist_eq_norm]
  refine (norm_integral_le_of_norm_le_const (C := ‖a - a'‖ * ‖Ψ‖)
    (Filter.Eventually.of_forall fun k => ?_)).trans (le_of_eq ?_)
  · rw [← sub_mul, norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm (a - a') k)
      (ContinuousMap.norm_coe_le_norm Ψ k) (norm_nonneg _) (norm_nonneg _)
  · change _ = (‖Ψ‖ * mK.real univ) * ‖a - a'‖
    ring

/-- If finite-orbit weights are dense, a continuous function that does not vanish
identically has a nonzero pairing with one of them. -/
theorem exists_mem_finiteWeights_integral_ne_zero [mK.IsOpenPosMeasure]
    (hdense : Dense (CompactRepresentativeWeights.finiteWeights (K := K) : Set C(K, ℂ)))
    (Ψ : C(K, ℂ)) {k₀ : K} (hk₀ : Ψ k₀ ≠ 0) :
    ∃ a ∈ CompactRepresentativeWeights.finiteWeights (K := K), ∫ k, a k * Ψ k ∂mK ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : (fun a : C(K, ℂ) => ∫ k, a k * Ψ k ∂mK) = fun _ => 0 :=
    (continuous_integral_mul mK Ψ).ext_on hdense continuous_const fun a ha => h a ha
  have h0 : ∫ k, star Ψ k * Ψ k ∂mK = 0 := congrFun hzero (star Ψ)
  have hreal : ∫ k, ‖Ψ k‖ ^ 2 ∂mK = 0 := by
    have h' : ∫ k, ((‖Ψ k‖ ^ 2 : ℝ) : ℂ) ∂mK = 0 := by
      rw [← h0]
      congr 1
      funext k
      rw [ContinuousMap.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [integral_complex_ofReal] at h'
    exact_mod_cast h'
  have hpos : 0 < ∫ k, ‖Ψ k‖ ^ 2 ∂mK :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := k₀)
      ((continuous_norm.comp Ψ.continuous).pow 2) (HasCompactSupport.of_compactSpace _)
      (fun k => by positivity) (by simpa using hk₀)
  exact hpos.ne' hreal

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- Finite-orbit weights have a finite-dimensional span of left translates as functions. -/
theorem finiteDimensional_span_leftTranslates {w : C(K, ℂ)}
    (hw : w ∈ CompactRepresentativeWeights.finiteWeights (K := K)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun t => w (k⁻¹ * t))) := by
  have : FiniteDimensional ℂ
      (FiniteVectors.orbitSpan CompactRepresentativeWeights.leftRegular w) := hw
  let L : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  have he : (FiniteVectors.orbitSpan CompactRepresentativeWeights.leftRegular w).map L =
      Submodule.span ℂ (Set.range fun k : K => fun t => w (k⁻¹ * t)) := by
    rw [FiniteVectors.orbitSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← he]
  infer_instance

end CompactPairing

/-! ## Transposition of a finite-dimensional family -/

/-- If the functions `F i` span a finite-dimensional space, then the functions
`i ↦ F i x` all lie in one finite-dimensional space. -/
theorem exists_finiteDimensional_transpose {I X : Type*} (Fm : I → X → ℂ)
    (h : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Fm))) :
    ∃ V : Submodule ℂ (I → ℂ), FiniteDimensional ℂ V ∧ ∀ x, (fun i => Fm i x) ∈ V := by
  let W := Submodule.span ℂ (Set.range Fm)
  let L : Module.Dual ℂ W →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun l i => l ⟨Fm i, Submodule.subset_span ⟨i, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨LinearMap.range L, inferInstance,
    fun x => ⟨(LinearMap.proj x).comp W.subtype, rfl⟩⟩

/-! ## Dense finite weights on compact subgroups of `G(F_∞)` -/

section Density

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

open scoped Classical in
/-- The representation of a subgroup `K` of `G(F_∞)` on `ℂ^(N × places)` obtained from a
matrix representation `rho` and the complex embeddings of the archimedean completions. -/
def infiniteSubgroupRepresentation {N : ℕ}
    (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) :
    Representation ℂ K (Fin N × NumberField.InfinitePlace F → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin N × NumberField.InfinitePlace F)
      (Fin N × NumberField.InfinitePlace F) ℂ ≃ₐ[ℂ]
      _).toAlgHom.toRingHom.toMonoidHom.comp
    ((placeMatrixRingHom F N).toMonoidHom.comp
      ((Units.coeHom _).comp
        ((RepresentationGrowth.infiniteMatrix F G rho).toMonoidHom.comp K.subtype)))

open scoped Classical in
/-- On a compact subgroup of `G(F_∞)`, the continuous functions with finite-dimensional
left-translation orbit are uniformly dense. -/
theorem dense_finiteWeights_infinite [LocallyOfFiniteType G.X.hom]
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) [CompactSpace K] :
    Dense (CompactRepresentativeWeights.finiteWeights (K := K) : Set C(K, ℂ)) := by
  obtain ⟨N, rho, hrho⟩ := Langlands.GroupScheme.affineLinearEmbeddingStatement_viaCorepresented
    F G (inferInstance : IsAffineHom G.X.hom) (inferInstance : LocallyOfFiniteType G.X.hom)
  let : IsClosedImmersion rho.hom.hom.left := hrho
  refine CompactRepresentativeWeights.dense_finiteWeights
    (infiniteSubgroupRepresentation F G rho K) (fun w => ?_) (fun c e hce => ?_)
  · change Continuous fun c : K => (placeMatrixRingHom F N
        (RepresentationGrowth.infiniteMatrix F G rho c.val :
          Matrix (Fin N) (Fin N) (InfiniteAdeleRing F))).mulVec w
    simp only [placeMatrixRingHom_apply]
    apply Continuous.matrix_mulVec _ continuous_const
    apply Continuous.matrix_blockDiagonal
    apply continuous_pi
    intro v
    apply Continuous.matrix_map _ (continuous_placeRingHom F v)
    exact Units.continuous_val.comp ((RepresentationGrowth.infiniteMatrix F G rho).continuous.comp
      continuous_subtype_val)
  · have h1 : placeMatrixRingHom F N
          (RepresentationGrowth.infiniteMatrix F G rho c.val :
            Matrix (Fin N) (Fin N) (InfiniteAdeleRing F)) =
        placeMatrixRingHom F N
          (RepresentationGrowth.infiniteMatrix F G rho e.val :
            Matrix (Fin N) (Fin N) (InfiniteAdeleRing F)) :=
      (Matrix.toLinAlgEquiv' : Matrix (Fin N × NumberField.InfinitePlace F)
        (Fin N × NumberField.InfinitePlace F) ℂ ≃ₐ[ℂ]
        _).injective hce
    exact Subtype.ext
      (infiniteMatrix_injective F G rho (Units.ext (placeMatrixRingHom_injective F N h1)))

end Density

/-! ## Test functions -/

section Tests

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A nonnegative smooth test function positive at the identity can be supported in any
identity neighborhood. -/
theorem exists_adelicBump {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    {V : Set (AdelicGroupPoints F G)} (hV : V ∈ 𝓝 1) :
    ∃ φ : AdelicGroupPoints F G → ℝ, IsAdelicTestFunction F G (fun x => (φ x : ℂ)) ∧
      tsupport φ ⊆ V ∧ (∀ x, 0 ≤ φ x) ∧ 0 < φ 1 := by
  obtain ⟨W, hW, hWV⟩ := exists_nhds_split_inv hV
  obtain ⟨h, hh, hsupp, hnn, hint⟩ := exists_normalizedAdelicTestFunction hd hW
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
    by_contra hne
    push Not at hne
    have h0 : h = fun _ => 0 := funext hne
    simp [h0] at hint
  refine ⟨fun x => h (x * x₀), ?_, ?_, fun x => hnn _, ?_⟩
  · simpa only [one_mul] using isAdelicTestFunction_comp_mul_mul hd hh 1 x₀
  · intro x hx
    have hx' : x * x₀ ∈ tsupport h := by
      rw [show (fun x => h (x * x₀)) = h ∘ Homeomorph.mulRight x₀ from rfl,
        tsupport_comp_eq_preimage] at hx
      exact hx
    have hmem := hWV _ (hsupp hx') _ (hsupp (subset_tsupport _ hx₀))
    simpa [div_eq_mul_inv, mul_assoc] using hmem
  · simpa using lt_of_le_of_ne (hnn x₀) (Ne.symm hx₀)

omit [LocallyOfFiniteType G.X.hom] in
theorem leftCompactKernelAverage_apply {K : Subgroup (InfiniteAdelicGroupPoints F G)} [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν] (w : C(K, ℂ))
    (h : AdelicGroupPoints F G → ℂ) (x : AdelicGroupPoints F G) :
    leftCompactKernelAverage ν w h x = ∫ k, w k * h ((ofInfinite F G k.val)⁻¹ * x) ∂ν := rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem rightCompactKernelAverage_apply {K : Subgroup (InfiniteAdelicGroupPoints F G)} [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν] (w : C(K, ℂ))
    (h : AdelicGroupPoints F G → ℂ) (x : AdelicGroupPoints F G) :
    rightCompactKernelAverage ν w h x = ∫ k, w k * h (x * ofInfinite F G k.val) ∂ν := rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- An adelic test function whose right translates and whose inverse's right translates
under `D.K` span finite-dimensional spaces is an ordinary Hecke test. -/
theorem mem_ordinary_space (D : TestCompacts F G) {f : AdelicGroupPoints F G → ℂ}
    (hf : IsAdelicTestFunction F G f)
    (hR : IsInfiniteSubgroupFiniteFunction F G D.K f)
    (hL : IsInfiniteSubgroupFiniteFunction F G D.K (fun x => f x⁻¹)) :
    f ∈ D.ordinary.space := by
  obtain ⟨hs, hc, L, hLo, hLf⟩ := hf
  have hs0 := hs
  obtain ⟨-, -, R, hRo, hRf⟩ := hs0
  obtain ⟨VR, hVR, hxR⟩ := exists_finiteDimensional_transpose _ hR
  obtain ⟨VL, hVL, hxL⟩ := exists_finiteDimensional_transpose _ hL
  have hfin : FiniteDimensional ℂ (VR ⊔ VL : Submodule ℂ (D.K → ℂ)) :=
    Submodule.finiteDimensional_sup _ _
  let lev : OpenSubgroup (FiniteAdelicGroupPoints F G) :=
    { toSubgroup := L ⊓ R ⊓ D.Kf.toSubgroup
      isOpen' := (hLo.inter hRo).inter D.Kf.isOpen }
  have hle : lev ≤ D.Kf := fun k hk => hk.2
  let b : D.ordinary.Bound := ⟨VR ⊔ VL, hfin, lev, hle⟩
  refine ⟨hs, ⟨tsupport f, hc, fun x hx => ⟨x, subset_tsupport _ hx, 1, mul_one _⟩⟩,
    fun x z => ?_, b, fun x => ?_, fun x => ?_, fun k hk x => hLf k hk.1.1 x,
    fun k hk x => hRf k hk.1.2 x⟩
  · have hz : z.val = 1 := z.property
    simp [hz, TestCompacts.ordinary]
  · refine Submodule.mem_sup_right ?_
    have := hxL x⁻¹
    simp only [mul_inv_rev, inv_inv] at this
    exact this
  · exact Submodule.mem_sup_left (hxR x)

end Tests

/-! ## Integrals against a continuous function on the norm-one group -/

section NormOneIntegrals

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- If the family `T k` has a jointly continuous family of left inverses `U k`, the points of
the norm-one group where some `ψ ∘ T k` does not vanish form a relatively compact set. -/
theorem exists_isCompact_normOne {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {ψ : AdelicGroupPoints F G → ℂ} (hψs : HasCompactSupport ψ)
    {T U : P → AdelicGroupPoints F G → AdelicGroupPoints F G}
    (hU : Continuous (Function.uncurry U)) (hUT : ∀ k x, U k (T k x) = x) :
    ∃ S : Set (normOneSubgroup F G), IsCompact S ∧ IsClosed S ∧
      ∀ k (h : normOneSubgroup F G), ψ (T k h.val) ≠ 0 → h ∈ S := by
  have hc : IsCompact (Function.uncurry U '' (univ ×ˢ tsupport ψ)) :=
    (isCompact_univ.prod hψs).image hU
  refine ⟨Subtype.val ⁻¹' (Function.uncurry U '' (univ ×ˢ tsupport ψ)),
    (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal.isCompact_preimage hc,
    hc.isClosed.preimage continuous_subtype_val, fun k h hne => ?_⟩
  exact ⟨(k, T k h.val), ⟨trivial, subset_tsupport _ hne⟩, hUT k h.val⟩

variable (m : Measure (normOneSubgroup F G)) [IsFiniteMeasureOnCompacts m]
  {c : normOneSubgroup F G → ℂ} (hc : Continuous c)
include hc

/-- Integrals of compactly supported translates against `c` depend continuously on the
translation parameter. -/
theorem continuous_integral_normOne {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P]
    {ψ : AdelicGroupPoints F G → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {T U : P → AdelicGroupPoints F G → AdelicGroupPoints F G}
    (hT : Continuous (Function.uncurry T)) (hU : Continuous (Function.uncurry U))
    (hUT : ∀ k x, U k (T k x) = x) :
    Continuous fun k => ∫ h, ψ (T k h.val) * c h ∂m := by
  obtain ⟨S, hS, -, hTS⟩ := exists_isCompact_normOne hψs hU hUT
  have : IsFiniteMeasure (m.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have heq : (fun k => ∫ h, ψ (T k h.val) * c h ∂m) =
      fun k => ∫ h in S, ψ (T k h.val) * c h ∂(m.restrict S) := by
    funext k
    rw [Measure.restrict_restrict_of_subset subset_rfl]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_).symm
    by_contra hne
    exact hh (hTS k h (left_ne_zero_of_mul hne))
  rw [heq]
  have hcont : Continuous fun q : P × normOneSubgroup F G => ψ (T q.1 q.2.val) * c q.2 :=
    (hψ.comp (hT.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).mul
      (hc.comp continuous_snd)
  exact continuous_parametric_integral_of_continuous hcont hS

/-- Fubini for a compact average of compactly supported translates against `c`. -/
theorem integral_average_normOne {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (mKP : Measure P) [IsFiniteMeasure mKP]
    {w : P → ℂ} (hw : Continuous w)
    {ψ : AdelicGroupPoints F G → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {T U : P → AdelicGroupPoints F G → AdelicGroupPoints F G}
    (hT : Continuous (Function.uncurry T)) (hU : Continuous (Function.uncurry U))
    (hUT : ∀ k x, U k (T k x) = x) :
    ∫ h, (∫ k, w k * ψ (T k h.val) ∂mKP) * c h ∂m =
      ∫ k, w k * ∫ h, ψ (T k h.val) * c h ∂m ∂mKP := by
  obtain ⟨S, hS, hSc, hTS⟩ := exists_isCompact_normOne hψs hU hUT
  have h1 (h : normOneSubgroup F G) : (∫ k, w k * ψ (T k h.val) ∂mKP) * c h =
      ∫ k, w k * ψ (T k h.val) * c h ∂mKP := (integral_mul_const (c h) _).symm
  have h2 (k : P) : w k * ∫ h, ψ (T k h.val) * c h ∂m =
      ∫ h, w k * ψ (T k h.val) * c h ∂m := by
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [h1, h2]
  refine integral_integral_swap_of_hasCompactSupport ?_ ?_
  · exact ((hw.comp continuous_snd).mul (hψ.comp (hT.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))))).mul
      (hc.comp continuous_fst)
  · refine HasCompactSupport.intro' (hS.prod isCompact_univ) (hSc.prod isClosed_univ)
      fun q hq => ?_
    have hq' : q.1 ∉ S := fun h => hq ⟨h, trivial⟩
    have h0 : ψ (T q.2 q.1.val) = 0 := by
      by_contra hne
      exact hq' (hTS q.2 q.1 hne)
    simp [Function.uncurry, h0]

end NormOneIntegrals

end NormOneDetectionProof

open NormOneDetectionProof

set_option maxHeartbeats 1000000 in
/-- Every irreducible unitary class of the norm-one group acts nontrivially on the
restriction of some ordinary adelic Hecke test. -/
theorem normOneDetection : NormOneDetectionStatement := by
  intro F _ _ G _ _ d hd D m _ π
  /- The matrix coefficient `c` of the distinguished unit vector `p`. -/
  set p := π.model.P.point with hp
  have hp1 : ‖p‖ = 1 := π.model.P.norm_point
  obtain ⟨c, hc_eq⟩ : ∃ c : normOneSubgroup F G → ℂ, ∀ h, c h = inner ℂ p (π.model.act h p) :=
    ⟨_, fun _ => rfl⟩
  have hact : Continuous fun h : normOneSubgroup F G => π.model.act h p :=
    continuous_induced_rng.2 (π.model.continuous p)
  have hc : Continuous c := by
    rw [show c = fun h => inner ℂ p (π.model.act h p) from funext hc_eq]
    exact continuous_const.inner hact
  have hc1 : c 1 = 1 := by
    have h1 : π.model.act 1 p = p := Subtype.ext (by simp [UnitaryModel.act])
    rw [hc_eq, h1, inner_self_eq_norm_sq_to_K, hp1]
    simp
  /- A bump function supported where `Re c > 0`. -/
  have hU : IsOpen {h : normOneSubgroup F G | 0 < (c h).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hc)
  obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hU
  have hV1 : (1 : AdelicGroupPoints F G) ∈ V := by
    have : (1 : normOneSubgroup F G) ∈ Subtype.val ⁻¹' V := by
      rw [hVU, Set.mem_ofPred_eq, hc1]
      norm_num
    exact this
  obtain ⟨φ, hφ, hφV, hφnn, hφ1⟩ := exists_adelicBump hd (hVo.mem_nhds hV1)
  have hpos (h : normOneSubgroup F G) (hne : φ h.val ≠ 0) : 0 < (c h).re := by
    have : h ∈ Subtype.val ⁻¹' V := hφV (subset_tsupport _ hne)
    rw [hVU] at this
    exact this
  have hemb := (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal
  let φc : C(AdelicGroupPoints F G, ℂ) := ⟨fun x => (φ x : ℂ), hφ.1.1⟩
  have hφs : HasCompactSupport (φc : AdelicGroupPoints F G → ℂ) := hφ.2.1
  have hIφ : (∫ h, φc h.val * c h ∂m) ≠ 0 := by
    have hcont : Continuous fun h : normOneSubgroup F G => φc h.val * c h :=
      (φc.continuous.comp continuous_subtype_val).mul hc
    have hsupp : HasCompactSupport fun h : normOneSubgroup F G => φc h.val * c h :=
      (hφs.comp_isClosedEmbedding hemb).mul_right
    have hre : 0 < ∫ h, (φc h.val * c h).re ∂m := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
        (Complex.continuous_re.comp hcont) (hsupp.comp_left Complex.zero_re) (fun h => ?_) ?_
      · show 0 ≤ ((φ h.val : ℂ) * c h).re
        rw [Complex.re_ofReal_mul]
        by_cases h0 : φ h.val = 0
        · simp [h0]
        · exact mul_nonneg (hφnn _) (hpos h h0).le
      · show ((φ (1 : normOneSubgroup F G).val : ℂ) * c 1).re ≠ 0
        rw [Complex.re_ofReal_mul, hc1]
        simpa using hφ1.ne'
    intro h0
    have hcomm := Complex.reCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport hsupp : Integrable _ m)
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, h0, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  /- Haar measure on the compact group `D.K` and its dense finite weights. -/
  have : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let : MeasurableSpace D.K := borel D.K
  have : BorelSpace D.K := ⟨rfl⟩
  let nK : Measure D.K := Measure.haar
  have hdense := dense_finiteWeights_infinite F G D.K
  obtain ⟨j, hj_eq⟩ : ∃ j : D.K → AdelicGroupPoints F G, ∀ k, j k = ofInfinite F G k.val :=
    ⟨_, fun _ => rfl⟩
  have hj : Continuous j := by
    rw [show j = fun k => ofInfinite F G k.val from funext hj_eq]
    exact (map_continuous (ofInfinite F G)).comp continuous_subtype_val
  have hj1 : j 1 = 1 := by
    rw [hj_eq]
    exact map_one (ofInfinite F G)
  have : SecondCountableTopology D.K :=
    TopologicalSpace.Subtype.secondCountableTopology (D.K : Set (InfiniteAdelicGroupPoints F G))
  have hTr : Continuous (Function.uncurry fun (k : D.K) (x : AdelicGroupPoints F G) => x * j k) :=
    continuous_snd.mul (hj.comp continuous_fst)
  have hUr : Continuous
      (Function.uncurry fun (k : D.K) (y : AdelicGroupPoints F G) => y * (j k)⁻¹) :=
    continuous_snd.mul (hj.comp continuous_fst).inv
  have hTl : Continuous
      (Function.uncurry fun (k : D.K) (x : AdelicGroupPoints F G) => (j k)⁻¹ * x) :=
    (hj.comp continuous_fst).inv.mul continuous_snd
  have hUl : Continuous (Function.uncurry fun (k : D.K) (y : AdelicGroupPoints F G) => j k * y) :=
    (hj.comp continuous_fst).mul continuous_snd
  /- A right weight `b`. -/
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C(D.K, ℂ), ∀ k, Ψ k = ∫ h, φc (h.val * j k) * c h ∂m :=
    ⟨⟨fun k => ∫ h, φc (h.val * j k) * c h ∂m,
      continuous_integral_normOne m hc φc.continuous hφs hTr hUr (fun k x => by simp)⟩,
      fun _ => rfl⟩
  have hΨ1 : Ψ 1 ≠ 0 := by
    rw [hΨ, hj1]
    simpa using hIφ
  obtain ⟨b, hb, hbΨ⟩ := exists_mem_finiteWeights_integral_ne_zero nK hdense Ψ hΨ1
  have hr0 : IsAdelicTestFunction F G (rightCompactKernelAverage nK b φc) :=
    isAdelicTestFunction_rightCompactKernelAverage nK hd b hφ
  obtain ⟨r, hr_eq⟩ : ∃ r : C(AdelicGroupPoints F G, ℂ),
      ⇑r = rightCompactKernelAverage nK b φc := ⟨⟨_, hr0.1.1⟩, rfl⟩
  have hr : IsAdelicTestFunction F G r := by
    rw [hr_eq]
    exact hr0
  /- A left weight `a`. -/
  obtain ⟨g, hg⟩ : ∃ g : C(D.K, ℂ), ∀ k, g k = ∫ h, r ((j k)⁻¹ * h.val) * c h ∂m :=
    ⟨⟨fun k => ∫ h, r ((j k)⁻¹ * h.val) * c h ∂m,
      continuous_integral_normOne m hc r.continuous hr.2.1 hTl hUl (fun k x => by simp)⟩,
      fun _ => rfl⟩
  have e1 := integral_average_normOne m hc nK b.continuous φc.continuous hφs hTr hUr
    (fun k x => by simp)
  have hg1 : g 1 = ∫ k, b k * Ψ k ∂nK := by
    rw [hg, hj1, inv_one]
    simp only [one_mul, hr_eq, rightCompactKernelAverage_apply, hΨ, ← hj_eq]
    exact e1
  have hg1ne : g 1 ≠ 0 := by
    rw [hg1]
    exact hbΨ
  obtain ⟨a, ha, hag⟩ := exists_mem_finiteWeights_integral_ne_zero nK hdense g hg1ne
  /- The ordinary test. -/
  have hrR : IsInfiniteSubgroupFiniteFunction F G D.K r := by
    rw [hr_eq]
    exact isInfiniteSubgroupFiniteFunction_rightCompactKernelAverage nK b φc
      (finiteDimensional_span_leftTranslates hb)
  have hF0 : leftCompactKernelAverage nK a r ∈ D.ordinary.space :=
    mem_ordinary_space D (isAdelicTestFunction_leftCompactKernelAverage nK hd a hr)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage nK a r hrR)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv nK a r
        (finiteDimensional_span_leftTranslates ha))
  obtain ⟨F0, hF0_eq⟩ : ∃ F0 : D.ordinary.space, F0.val = leftCompactKernelAverage nK a r :=
    ⟨⟨_, hF0⟩, rfl⟩
  refine ⟨D.restrict F0, LinearMap.mem_range_self _ _, fun h0 => hag ?_⟩
  have hint : Integrable (fun h => D.restrict F0 h • π.model.act h p) m :=
    ((D.restrict F0).continuous.smul hact).integrable_of_hasCompactSupport
      (D.restrict F0).hasCompactSupport.smul_right
  have e := integral_average_normOne m hc nK a.continuous r.continuous hr.2.1 hTl hUl
    (fun k x => by simp)
  have hia := UnitaryModel.integrated_apply π.model m (D.restrict F0) p
  have key : inner ℂ p (π.model.integrated m (D.restrict F0) p) = ∫ k, a k * g k ∂nK := by
    rw [hia, ← integral_inner hint]
    simp only [inner_smul_right, TestCompacts.restrict_apply, hF0_eq,
      leftCompactKernelAverage_apply, ← hj_eq, ← hc_eq, hg]
    exact e
  rw [h0, zero_apply, inner_zero_right] at key
  exact key.symm

end Langlands.Stabilization.Ordinary.Spectral
