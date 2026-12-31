import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReduction
import Langlands.Endoscopy.LieTrace.NullTripleProof
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # Regular kernel vanishing by descent and Fourier dilation -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open Endoscopy.Weighted.RationalLie (Space)
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
open AdjointDescent UnitConjugation Hecke.TestFunction

namespace AdjointDescent.Datum

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Datum F}

/-- Passing to the quotient by covariance relations, the annihilator of
cone-supported forms is represented by tests vanishing on the cone. -/
private lemma offConeRep (f : SchwartzBruhat A.V)
    (hf : ∀ T ∈ Distribution.supportedOn A.cone, A.Covariant T → T f = 0) :
    ∃ h : SchwartzBruhat A.V, (∀ v ∈ A.cone, h v = 0) ∧
      ∀ T, A.Covariant T → T f = T h := by
  let N : Submodule ℂ (SchwartzBruhat A.V) :=
    { carrier := {g | ∃ h : SchwartzBruhat A.V, (∀ v ∈ A.cone, h v = 0) ∧
        ∀ T, A.Covariant T → T g = T h}
      zero_mem' := ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩
      add_mem' := by
        rintro g k ⟨h, hh, he⟩ ⟨l, hl, hk⟩
        refine ⟨h + l, fun v hv => ?_, fun T hT => ?_⟩
        · change h v + l v = 0
          rw [hh v hv, hl v hv, add_zero]
        · rw [map_add, map_add, he T hT, hk T hT]
      smul_mem' := by
        rintro c g ⟨h, hh, he⟩
        refine ⟨c • h, fun v hv => ?_, fun T hT => ?_⟩
        · change c • h v = 0
          rw [hh v hv, smul_zero]
        · rw [map_smul, map_smul, he T hT] }
  change f ∈ N
  by_contra hnot
  obtain ⟨S, hSf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hkill (g) (hg : g ∈ N) : S g = 0 := by
    have : S g ∈ N.map S := Submodule.mem_map_of_mem hg
    rwa [hS, Submodule.mem_bot] at this
  refine hSf (hf S (fun g hg => hkill g ⟨g, hg, fun _ _ => rfl⟩) ?_)
  intro g k h e
  have := hkill (h - (A.χ g : ℂ) • k) ⟨0, fun _ _ => rfl, by
    intro T hT
    rw [map_zero, map_sub, map_smul, smul_eq_mul, hT g k h e, sub_self]⟩
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this

private lemma covDil {T : Distribution A.V} (hT : A.Covariant T) (s : Fˣ) :
    A.Covariant (T.comp (scalarDilation s).toLinearMap) := by
  intro g f h e
  apply hT g (scalarDilation s f) (scalarDilation s h)
  intro v
  simp only [scalarDilation_apply, e, Units.smul_def, map_smul]

private lemma regDil {T : Distribution A.V} (hT : A.RegularForm T) (s : Fˣ) :
    A.RegularForm (T.comp (scalarDilation s).toLinearMap) := by
  obtain ⟨ht, v, hv, a, ha⟩ := hT
  refine ⟨covDil ht s, v, hv, s⁻¹ * a, ?_⟩
  intro f hf
  apply ha (scalarDilation s f)
  rintro _ ⟨g, rfl⟩
  rw [scalarDilation_apply, ← mul_smul]
  exact hf _ ⟨g, rfl⟩

private lemma regDifferences {f : SchwartzBruhat A.V} (hf : A.RegularKernel f)
    (s : Fˣ) (cs : List ℂ) : A.RegularKernel (A.differences s cs f) := by
  induction cs generalizing f with
  | nil => exact hf
  | cons c cs ih =>
    apply ih (f := scalarDilation s f - c • f)
    intro T hT
    have he : T (scalarDilation s f) = 0 := hf _ (regDil hT s)
    rw [map_sub, map_smul, he, hf T hT, smul_zero, sub_zero]

private def Eigen (A : Datum F) (s : Fˣ) (c : ℂ) (f : SchwartzBruhat A.V) : Prop :=
  ∀ T, A.Covariant T → T (scalarDilation s f) = c * T f

private lemma eigenPow {s : Fˣ} {c : ℂ} {f : SchwartzBruhat A.V} (he : A.Eigen s c f)
    {T : Distribution A.V} (hT : A.Covariant T) (n : ℕ) :
    T (scalarDilation (s ^ n) f) = c ^ n * T f := by
  induction n with
  | zero =>
    have h : scalarDilation (1 : Fˣ) f = f := by ext v; simp
    rw [pow_zero, pow_zero, one_mul, h]
  | succ n ih =>
    have h : scalarDilation (s ^ (n + 1)) f = scalarDilation (s ^ n) (scalarDilation s f) := by
      ext v
      simp only [scalarDilation_apply, pow_succ, mul_inv_rev, mul_smul]
    rw [h, pow_succ', mul_assoc, ← ih]
    exact he _ (covDil hT (s ^ n))

private lemma separateSupport {f : SchwartzBruhat A.V} (hf : ∀ v ∈ A.cone, f v = 0) :
    ∃ U : Set A.V, IsClopen U ∧ (0 : A.V) ∉ U ∧ Function.support f ⊆ U ∧
      ∀ (g : rationalPoints A.G) v, A.action g v ∈ U ↔ v ∈ U := by
  classical
  have hi (v : Function.support f) : ∃ U : Set A.V, IsClopen U ∧ (0 : A.V) ∉ U ∧ v.val ∈ U ∧
      ∀ (g : rationalPoints A.G) w, A.action g w ∈ U ↔ w ∈ U := by
    have hn : ¬ LieTrace.NullDirection A.G v.val.val := fun h => v.property (hf v.val h)
    unfold LieTrace.NullDirection at hn
    push Not at hn
    obtain ⟨p, hp, he, hn⟩ := hn
    obtain ⟨U, hu, hv, hsub⟩ := exists_isClopen_mem_of_isOpen
      (isClosed_singleton (X := F) (x := p 0)).isOpen_compl
      (show p v.val.val ∈ ({p 0} : Set F)ᶜ from hn)
    refine ⟨(fun w : A.V => p w.val) ⁻¹' U, hu.preimage (hp.comp continuous_subtype_val),
      fun h => hsub h rfl, hv, ?_⟩
    intro g w
    change p (g • w.val) ∈ U ↔ p w.val ∈ U
    rw [he]
  choose U hu hz hv he using hi
  obtain ⟨s, hs⟩ := (isCompact_support f).elim_finite_subcover U (fun i => (hu i).isOpen)
    (fun v h => Set.mem_iUnion.mpr ⟨⟨v, h⟩, hv ⟨v, h⟩⟩)
  refine ⟨_, isClopen_biUnion_finset (fun i (_ : i ∈ s) => hu i), ?_, hs, ?_⟩
  · simp only [Set.mem_iUnion, not_exists]
    exact fun i _ => hz i
  · intro g w
    simp only [Set.mem_iUnion, he]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma contracts {W : Type*} [AddCommGroup W] [Module F W] [TopologicalSpace W]
    [ContinuousSMul F W] {s : Fˣ} (hs : Tendsto (fun n : ℕ => (s : F) ^ n) atTop (𝓝 0))
    {U : Set W} (hU : IsClopen U) (h0 : (0 : W) ∉ U) (f : SchwartzBruhat W) :
    ∃ n : ℕ, ∀ v ∈ U, scalarDilation (s ^ n) f v = 0 := by
  let P := (fun p : F × W => p.1 • p.2) ⁻¹' Uᶜ
  have ho : IsOpen P := hU.isClosed.isOpen_compl.preimage continuous_smul
  have hsub : {(0 : F)} ×ˢ Function.support f ⊆ P := by
    rintro ⟨a, v⟩ ⟨ha, _⟩
    obtain rfl : a = 0 := ha
    change (0 : F) • v ∉ U
    rwa [zero_smul]
  obtain ⟨B, C, hb, _, hz, hc, hbc⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_support f) ho hsub
  obtain ⟨n, hn⟩ := (hs.eventually (hb.mem_nhds (hz (Set.mem_singleton _)))).exists
  refine ⟨n, fun v hv => ?_⟩
  rw [scalarDilation_apply]
  by_contra h
  have h' : (s : F) ^ n • ((s ^ n)⁻¹ • v) ∉ U :=
    hbc (show ((s : F) ^ n, (s ^ n)⁻¹ • v) ∈ B ×ˢ C from ⟨hn, hc h⟩)
  rw [← Units.val_pow_eq_pow_val] at h'
  exact h' (by change s ^ n • ((s ^ n)⁻¹ • v) ∈ U; rwa [smul_inv_smul])

/-- A nonzero eigenvalue forces the class to be detected on the cone. -/
private lemma eigenLocal {s : Fˣ} (hs : Tendsto (fun n : ℕ => (s : F) ^ n) atTop (𝓝 0))
    {c : ℂ} (hc : c ≠ 0) {f : SchwartzBruhat A.V} (he : A.Eigen s c f)
    (hf : ∀ T ∈ Distribution.supportedOn A.cone, A.Covariant T → T f = 0)
    (T) (hT : A.Covariant T) : T f = 0 := by
  classical
  obtain ⟨k, hk, hfk⟩ := offConeRep f hf
  obtain ⟨U, hu, hz, hsub, hi⟩ := separateSupport hk
  let L := Distribution.multiplyTest (LocallyConstant.charFn ℂ hu)
  have hL (g : SchwartzBruhat A.V) (v : A.V) : L g v = if v ∈ U then g v else 0 := by
    change U.indicator (fun _ => (1 : ℂ)) v * g v = _
    by_cases hv : v ∈ U <;> simp [hv]
  have hTL : A.Covariant (T.comp L) := by
    intro g u w hw
    apply hT g (L u) (L w)
    intro v
    rw [hL, hL, hw, hi]
  have hLk : L k = k := by
    ext v
    rw [hL]
    split
    · rfl
    · exact Eq.symm (Classical.byContradiction fun h => ‹v ∉ U› (hsub h))
  obtain ⟨n, hn⟩ := contracts hs hu hz k
  have hzero : L (scalarDilation (s ^ n) k) = 0 := by
    ext v
    rw [hL]
    split
    · exact hn v ‹_›
    · rfl
  have e := eigenPow he hTL n
  have hd : (T.comp L) (scalarDilation (s ^ n) f) = (T.comp L) (scalarDilation (s ^ n) k) :=
    hfk _ (covDil hTL (s ^ n))
  rw [hd, hfk _ hTL, LinearMap.comp_apply, LinearMap.comp_apply, hzero, hLk, map_zero] at e
  rw [hfk _ hT]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hc)

private lemma eigenDifferences {s : Fˣ} {c : ℂ} {f : SchwartzBruhat A.V} (he : A.Eigen s c f)
    (cs : List ℂ) (hne : ∀ a ∈ cs, c ≠ a) {T} (hT : A.Covariant T)
    (h : T (A.differences s cs f) = 0) : T f = 0 := by
  induction cs generalizing f with
  | nil => exact h
  | cons a cs ih =>
    have he' : A.Eigen s c (scalarDilation s f - a • f) := by
      intro S hS
      have he2 : S (scalarDilation s (scalarDilation s f)) = c * S (scalarDilation s f) :=
        he _ (covDil hS s)
      simp only [map_sub, map_smul, smul_eq_mul, he2, he S hS]
      ring
    have hz := ih he' (fun a ha => hne a (List.mem_cons_of_mem _ ha)) h
    rw [map_sub, map_smul, smul_eq_mul, he _ hT, ← sub_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hne a List.mem_cons_self))

section Fourier
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [TopologicalSpace W] [IsModuleTopology F W] [MeasurableSpace W] [BorelSpace W]
  {B : LinearMap.BilinForm F W}

/-- A linear isometry for a nondegenerate bilinear form has determinant
of square one, hence preserves every additive Haar measure. -/
private lemma preserves (hn : B.Nondegenerate) (vol : AdditiveHaarMeasure W)
    (e : W ≃ₗ[F] W) (he : ∀ x y, B (e x) (e y) = B x y) :
    MeasurePreserving e vol.measure vol.measure := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  have := IsModuleTopology.toContinuousSMul F W
  let i := B.toDual hn
  have hi : e.toLinearMap.dualMap.comp (i.conj e.toLinearMap) = LinearMap.id := by
    apply LinearMap.ext
    intro L
    apply LinearMap.ext
    intro a
    change B (e (i.symm L)) (e a) = L a
    rw [he]
    exact congrArg (fun z : Module.Dual F W => z a) (i.apply_symm_apply L)
  have hd := congrArg LinearMap.det hi
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id] at hd
  have hc : (i.conj e.toLinearMap).det = e.toLinearMap.det := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [hc] at hd
  let d := LinearEquiv.det e
  have hdd : d * d = 1 := by
    apply Units.ext
    simpa only [Units.val_mul, LinearEquiv.coe_det, Units.val_one, d] using hd
  let χ : Fˣ →* ℝ≥0 := distribHaarChar F
  have hχsq : χ d * χ d = 1 := by rw [← map_mul, hdd, map_one]
  have hχ : χ d = 1 := by
    apply NNReal.eq
    have h : (χ d : ℝ) * (χ d : ℝ) = 1 := by exact_mod_cast hχsq
    exact (mul_self_inj_of_nonneg (χ d).coe_nonneg (by exact zero_le_one)).mp (by simpa using h)
  refine ⟨(IsModuleTopology.continuous_of_linearMap e.toLinearMap).measurable, ?_⟩
  rw [map_linearEquiv_addHaar, show distribHaarChar F d = 1 from hχ, inv_one, one_smul]

private lemma equivariant (ψ : UnitaryAdditiveCharacter F) (hb : B.IsSymm)
    (hn : B.Nondegenerate) (vol : AdditiveHaarMeasure W)
    (e : W ≃ₗ[F] W) (he : ∀ x y, B (e x) (e y) = B x y)
    (f h : SchwartzBruhat W) (heq : ∀ v, h v = f (e v)) (v : W) :
    pairingFourierSB ψ hb hn vol h v = pairingFourierSB ψ hb hn vol f (e v) := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  have := IsModuleTopology.toContinuousSMul F W
  let E : W ≃ₜ W := ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩
  have hm : MeasurePreserving E vol.measure vol.measure := preserves hn vol e he
  rw [pairingFourierSB_apply, pairingFourierSB_apply,
    ← hm.integral_comp E.toMeasurableEquiv.measurableEmbedding (fun x => (ψ (B (e v) x) : ℂ) * f x)]
  apply integral_congr_ae
  filter_upwards [] with w
  change _ = (ψ (B (e v) (e w)) : ℂ) * f (e w)
  rw [he, heq]

private lemma fourierSquare (ψ : UnitaryAdditiveCharacter F) (hb : B.IsSymm)
    (hn : B.Nondegenerate) (vol : AdditiveHaarMeasure W) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : SchwartzBruhat W, pairingFourierSB ψ hb hn vol
      (pairingFourierSB ψ hb hn vol f) = c • scalarDilation (-1 : Fˣ) f := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  have := locallyCompactSpace_of_finiteDimensional F W
  have := secondCountableTopology_of_finiteDimensional F W
  have := compactOpenExhaustion_of_finiteDimensional F W
  obtain ⟨k, hk, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier vol.measure
    (isSelfDualBicharacter_pairingCharacter ψ hb hn)
  refine ⟨k, by exact_mod_cast hk.ne', fun f => ?_⟩
  ext v
  change _ = (k : ℂ) * scalarDilation (-1 : Fˣ) f v
  rw [scalarDilation_apply, inv_neg, inv_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_smul]
  exact hi f f.property v

end Fourier

set_option maxHeartbeats 800000 in
private lemma fourierData [CharZero F] (A : Datum F) :
    ∃ L : Module.End ℂ (SchwartzBruhat A.V),
      (∀ T, A.Covariant T → A.Covariant (T.comp L)) ∧
      (∀ (s : Fˣ) f, L (scalarDilation s f) =
        (((distribHaarChar F s : ℝ) ^ Module.finrank F A.V : ℝ) : ℂ) • scalarDilation s⁻¹ (L f)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ f, L (L f) = c • scalarDilation (-1 : Fˣ) f := by
  let : IsModuleTopology F A.V := isModuleTopology_submodule
    (LieAlgebra.derivedSeries F (Space A.G) 1).toSubmodule
  let : MeasurableSpace A.V := borel A.V
  let : BorelSpace A.V := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F A.V
  have := locallyCompactSpace_of_finiteDimensional F A.V
  have := secondCountableTopology_of_finiteDimensional F A.V
  have := t2Space_of_finiteDimensional F A.V
  have : LieAlgebra.HasCentralRadical F (Space A.G) :=
    Lie.hasCentralRadical_of_isConnectedReductive A.G A.reductive
  have : LieAlgebra.IsKilling F A.V := Langlands.Algebra.isKilling_derived_of_radical_eq_center
    (LieAlgebra.HasCentralRadical.radical_eq_center (R := F) (L := Space A.G))
  let B := killingForm F A.V
  have hb : B.IsSymm := ⟨LieModule.traceForm_comm F A.V A.V⟩
  have hn : B.Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate F A.V
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  let vol : AdditiveHaarMeasure A.V := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  refine ⟨pairingFourierSB ψ hb hn vol, ?_, ?_, fourierSquare ψ hb hn vol⟩
  · intro T ht g f h he
    apply ht g (pairingFourierSB ψ hb hn vol f) (pairingFourierSB ψ hb hn vol h)
    exact equivariant ψ hb hn vol (A.action g).toLinearEquiv
      (LieAlgebra.killingForm_of_equiv_apply (A.action g)) f h he
  · intro s f
    rw [pairingFourierSB_scalarDilation, ← NNReal.coe_pow]
    ext v
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, SetLike.val_smul, Pi.smul_apply,
      NNReal.smul_def, Complex.real_smul, smul_eq_mul]

private lemma reciprocal {δ : ℝ} (hδ : 0 < δ) {c a : ℂ} (hc : δ < ‖c‖ ^ 2)
    (ha : δ < ‖a‖ ^ 2) : (δ : ℂ) / c ≠ a := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hδ.not_ge hc.le
  intro h
  have he := congrArg norm ((div_eq_iff hc0).mp h)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_mul] at he
  have hlt := (mul_lt_mul_of_pos_right ha hδ).trans (mul_lt_mul_of_pos_left hc (hδ.trans ha))
  rw [← mul_pow, ← he, sq] at hlt
  exact (lt_irrefl _) hlt

private lemma noEigen [CharZero F] {s : Fˣ} {cs : List ℂ}
    (hs : Tendsto (fun n : ℕ => (s : F) ^ n) atTop (𝓝 0))
    (hcs : ∀ c ∈ cs, (distribHaarChar F s : ℝ) ^ Module.finrank F A.V < ‖c‖ ^ 2)
    (hp : ∀ T ∈ Distribution.supportedOn A.cone, A.Covariant T →
        ∀ f, T (A.differences s cs f) = 0)
    {c : ℂ} (hmem : c ∈ cs) {f} (he : A.Eigen s c f) (T) (hT : A.Covariant T) : T f = 0 := by
  let δ := (distribHaarChar F s : ℝ) ^ Module.finrank F A.V
  have hδ : 0 < δ := pow_pos (by exact_mod_cast distribHaarChar_pos (A := F) (g := s)) _
  have hc : δ < ‖c‖ ^ 2 := hcs _ hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hδ.not_ge hc.le
  obtain ⟨L, hL, hd, k, hk, hi⟩ := fourierData A
  have he' : A.Eigen s ((δ : ℂ) / c) (L f) := by
    intro S hS
    have ee : S (scalarDilation s (L (scalarDilation s f))) = c * S (scalarDilation s (L f)) :=
      he _ (hL _ (covDil hS s))
    have hcancel : scalarDilation s (scalarDilation s⁻¹ (L f)) = L f := by
      ext v
      simp only [scalarDilation_apply, inv_inv, smul_inv_smul]
    rw [hd, map_smul, hcancel, map_smul, smul_eq_mul] at ee
    rw [div_mul_eq_mul_div, eq_div_iff hc0, mul_comm _ c]
    exact ee.symm
  have hz (S) (hS : A.Covariant S) : S (L f) = 0 := by
    refine eigenLocal hs (div_ne_zero (by exact_mod_cast hδ.ne') hc0) he' ?_ S hS
    intro R hr hR
    exact eigenDifferences he' cs (fun a ha => reciprocal hδ hc (hcs a ha)) hR (hp R hr hR _)
  have h : T (scalarDilation (-1 : Fˣ) (L (L f))) = 0 := hz _ (hL _ (covDil hT (-1 : Fˣ)))
  have hneg : scalarDilation (-1 : Fˣ) (scalarDilation (-1 : Fˣ) f) = f := by
    ext v
    simp only [scalarDilation_apply, inv_neg, inv_one, Units.smul_def, Units.val_neg,
      Units.val_one, neg_one_smul, neg_neg]
  rw [hi, map_smul, hneg, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hk

private lemma density [CharZero F] (hom : AdjointNullHomogeneityStatement)
    (off : AdjointOffNullStatement) (A : Datum F) : A.Density := by
  induction A using WellFounded.induction (measure (fun B : Datum F => Module.finrank F B.V)).wf with
  | h A ih =>
    intro f hf T hT
    have step := off A ih
    by_cases hd : 0 < Module.finrank F A.V
    · obtain ⟨s, cs, hs, hcs, hp⟩ := hom A hd
      have annih (S) (hS : A.Covariant S) : S (A.differences s cs f) = 0 := by
        obtain ⟨k, hk, he⟩ := offConeRep (A.differences s cs f) (fun R hr hR => hp R hr hR f)
        have hreg : A.RegularKernel k := by
          intro R hR
          rw [← he _ hR.1]
          exact regDifferences hf s cs R hR
        rw [he S hS]
        exact step k hreg (fun _ => hk) S hS
      have remove (ds : List ℂ) (hsub : ds ⊆ cs) (g : SchwartzBruhat A.V)
          (hz : ∀ S, A.Covariant S → S (A.differences s ds g) = 0) :
          ∀ S, A.Covariant S → S g = 0 := by
        induction ds generalizing g with
        | nil => exact hz
        | cons c ds ih =>
          have he : A.Eigen s c g := by
            intro S hS
            have heq := ih (fun a ha => hsub (List.mem_cons_of_mem _ ha))
              (scalarDilation s g - c • g) hz S hS
            rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at heq
          exact noEigen hs hcs hp (hsub List.mem_cons_self) he
      exact remove cs (fun _ h => h) f annih T hT
    · exact step f hf (fun h => (hd h).elim) T hT

end AdjointDescent.Datum

open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

section Orbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {x : rationalPoints M.G}
  {H : Subgroup (rationalPoints M.G)} (h : H ≤ (rationalTwist M.α).centralizer x)
  (m : OrbitMeasure M.D.dg H)

private lemma integrable_of_mass (hu : AdmissibleCharacter M) (hw : H ≤ M.D.ω.ker)
    (hm : ∀ K, IsCompact K → m.ν (cosetOrbit (rationalTwist M.α) x h ⁻¹' K) < ⊤)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    Integrable (weightedOrbit (rationalTwist M.α) x h M.D.ω f) m.ν := by
  let B := rationalTwist M.α
  have hc : Continuous (rationalPoints.mapEquiv M.α) :=
    Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
  have ho : Continuous (fun a => B.conj a x) :=
    (continuous_id.inv.mul continuous_const).mul hc
  have hcont : Continuous (weightedOrbit B x h M.D.ω f) := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    rw [weightedOrbit, dite_eq_left hw]
    exact M.D.continuous.mul (f.continuous.comp ho)
  have hs : Function.support (weightedOrbit B x h M.D.ω f) ⊆
      cosetOrbit B x h ⁻¹' Function.support f := by
    intro q hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    rw [Function.mem_support, weightedOrbit, dite_eq_left hw, descend_mk] at hq
    exact right_ne_zero_of_mul hq
  obtain ⟨C, hC⟩ := (isCompact_support f).exists_bound_of_continuousOn f.continuous.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset hs).mp
    (IntegrableOn.of_bound (hm _ (isCompact_support f)) hcont.aestronglyMeasurable (max 0 C) ?_)
  filter_upwards [] with q
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  rw [weightedOrbit, dite_eq_left hw, descend_mk, norm_mul, hu.1, one_mul]
  by_cases hf : f (B.conj a x) = 0
  · rw [hf, norm_zero]
    exact le_max_left _ _
  · exact (hC _ hf).trans (le_max_right _ _)

private lemma orbital_pullback (hw : H ≤ M.D.ω.ker) (g : rationalPoints M.G)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    orbital (rationalTwist M.α) x h m M.D.ω
        (pullback (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g) f) =
      (M.D.ω g : ℂ) * orbital (rationalTwist M.α) x h m M.D.ω f := by
  let B := rationalTwist M.α
  have he (z : rationalPoints M.G) :
      BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g z = B.conj g⁻¹ z := by
    change _ = (g⁻¹)⁻¹ * z * rationalPoints.mapEquiv M.α g⁻¹
    rw [inv_inv, map_inv]
    rfl
  unfold orbital
  rw [← (m.compat.right_invariant g⁻¹).integral_comp
    (rightTranslate H g⁻¹).toMeasurableEquiv.measurableEmbedding (weightedOrbit B x h M.D.ω f),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  change weightedOrbit B x h M.D.ω _ (Quotient.mk _ a) =
    (M.D.ω g : ℂ) * weightedOrbit B x h M.D.ω f (rightTranslate H g⁻¹ (Quotient.mk _ a))
  rw [rightTranslate_mk, weightedOrbit, weightedOrbit, dite_eq_left hw, dite_eq_left hw,
    descend_mk, descend_mk, pullback_apply, he, B.conj_mul, map_mul, map_inv, Units.val_mul]
  rw [← mul_assoc, mul_left_comm (M.D.ω g : ℂ) (M.D.ω a : ℂ), Units.mul_inv, mul_one]

end Orbit

/-- Recover convergence and singular vanishing from the two adjoint and two
orbital hypotheses. -/
theorem singularOrbitalReduction : SingularOrbitalReductionStatement := by
  classical
  intro hom off mass slice F _ _ _ _ _ M hu x hx hω
  obtain ⟨H, h, m, hm⟩ := mass M x
  have hw := h.trans hω
  have hi := integrable_of_mass h m hu hw hm
  let B := rationalTwist M.α
  let T : Distribution (rationalPoints M.G) := integrateForms m.ν (weightedRestriction B x h M.D.ω) hi
  have ht : T ∈ Distribution.supportedOn (Set.range fun g => B.conj g x) := by
    intro f hf
    have hz : weightedOrbit B x h M.D.ω f = 0 := by
      funext q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      rw [weightedOrbit, dite_eq_left hw, descend_mk, hf _ ⟨a, rfl⟩, mul_zero, Pi.zero_apply]
    change orbital B x h m M.D.ω f = 0
    simp [orbital, hz]
  obtain ⟨A, L, hreg, hfac⟩ := slice M hu x hx hω
  obtain ⟨S, _, hs, he⟩ := hfac T ht (orbital_pullback h m hw)
  refine ⟨H, h, m, fun f => ⟨hi f, ?_⟩⟩
  intro hf
  change T f = 0
  rw [he, LinearMap.comp_apply]
  apply AdjointDescent.Datum.density hom off A (L f) _ S hs
  intro R hR
  obtain ⟨p, c, hp⟩ := hreg R hR {f}
  let k : M.tests.Test := f
  change k ∈ M.tests.kernel at hf
  rw [Tests.kernel, Submodule.mem_iInf] at hf
  have hz : M.D.normalized M.d p f = 0 := hf p
  rw [hp f (Finset.mem_singleton_self _), hz, mul_zero]

end Langlands.Stabilization.Local.WeightedPadic
