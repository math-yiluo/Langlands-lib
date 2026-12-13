import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Automorphic.OperatorScalarCentralCharacter
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Automorphic.BlockShapeLeviIdeleOrbit

/-! # The central character on local torsion for a spherical cuspidal realization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain KTheory
open Langlands.Automorphic.ContinuousRationalFunctions
open Langlands.GeneralLinear (scalar)
open Langlands.Classification (HasScalarCharacter)
open scoped Classical NNReal

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ}
  {S : CuspidalOperatorRealization K r} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  (hχ : S.HasCentralCharacter χ)

private local instance scalarCentralRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance scalarCentralStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralRealizationAddCommGroup {d : ℕ} (S : OperatorRealization K d) :
    AddCommGroup S.Space := Submodule.addCommGroup _

include hχ in
theorem centralIdeleCharacter_positive_of_splitCentre (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (t : ℝ≥0ˣ) : centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1 := by
  obtain ⟨f, x, hfx⟩ := S.realization.exists_evaluate_ne_zero S.irreducible
  have h := S.realization.centralCharacter_evaluate χ hχ f (PositiveRealIdeles.full K t) x
  rw [hS _ (CuspidalPairPoles.isPositiveArchimedeanScalar_positiveRealIdeles t) f x] at h
  exact Units.ext (mul_right_cancel₀ hfx (h.symm.trans (one_mul _).symm))

variable (v : HeightOneSpectrum (𝓞 K))

include hχ in
theorem scalar_finite_centralIdeleCharacter (a : (FiniteCompletion K v)ˣ)
    (f : S.realization.Space) :
    S.realization.localRepresentation v (scalar a) f =
      (centralIdeleCharacter K χ (finiteIdeleInclusion K v a) : ℂ) • f := by
  apply (S.realization.finiteIdeleInclusion_mem_centralCharacterSubgroup_iff χ v a).mp _ f
  exact fun g x => S.realization.centralCharacter_evaluate χ hχ g _ x


/-- Restriction of an idele class character through the given identification of completions. -/
def kpTraceLocalCharacter (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) : (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ :=
  (centralIdeleCharacter K χ).toMonoidHom.comp
    ((finiteIdeleInclusion K v).toMonoidHom.comp (Units.map e.symm.toMonoidHom))

private theorem scalar_eq_of_intertwiner {G W U : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] {π : Representation ℂ G W} {π' : Representation ℂ G U}
    {f : π.IntertwiningMap π'} (hf : f.toLinearMap ≠ 0) (g : G) {c d : ℂ}
    (hc : ∀ w, π g w = c • w) (hd : ∀ u, π' g u = d • u) : c = d := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have he := Representation.IntertwiningMap.isIntertwining _ _ f g x
  rw [hc, hd, map_smul] at he
  exact smul_left_injective ℂ hx he

include hχ in
set_option maxHeartbeats 650000 in
theorem eq_kpTraceLocalCharacter (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion) W}
    {ω : (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ}
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hω : HasScalarCharacter τ scalar ω) : ω = kpTraceLocalCharacter v χ e := by
  obtain ⟨f, hf⟩ := ht.1
  apply MonoidHom.ext
  intro a
  apply Units.ext
  let b := Units.map e.symm.toMonoidHom a
  have he : Matrix.GeneralLinearGroup.map e.toRingHom (scalar (n := r + 1) b) = scalar a := by
    rw [Matrix.GeneralLinearGroup.map_scalar]
    apply congrArg (scalar (n := r + 1))
    exact Units.ext (e.apply_symm_apply a.val)
  refine scalar_eq_of_intertwiner (f := f) hf (scalar b) ?_ (scalar_finite_centralIdeleCharacter hχ v b)
  intro x
  rw [MonoidHom.comp_apply, he]
  exact hω a x

omit [CompactSpace (AdeleQuotient K)] in
private theorem scalar_mem_localIntegral_of_pow_eq_one (hn : n ≠ 0)
    (a : (FiniteCompletion K v)ˣ) (ha : a ^ n = 1) :
    scalar a ∈ FiniteAdelicGL.localIntegral K (r + 1) v := by
  have h (b : (FiniteCompletion K v)ˣ) (hb : b ^ n = 1) :
      ∀ i j, (scalar (n := r + 1) b) i j ∈ v.adicCompletionIntegers K := by
    have hb' : b.val ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_contra! hlt
      have hp := one_lt_pow₀ hlt hn
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hb, Units.val_one, map_one] at hp
      exact lt_irrefl _ hp
    intro i j
    change Matrix.diagonal (fun _ : Fin (r + 1) => b.val) i j ∈ _
    by_cases hij : i = j
    · simpa [hij] using hb'
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact zero_mem _
  rw [FiniteAdelicGL.mem_localIntegral]
  refine ⟨h a ha, ?_⟩
  rw [← map_inv]
  exact h a⁻¹ (by rw [inv_pow, ha, inv_one])

include hχ in
theorem centralIdeleCharacter_finite_torsion_of_spherical (hn : n ≠ 0)
    (hs : ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) v, S.realization.localRepresentation v k f = f)
    (a : (FiniteCompletion K v)ˣ) (ha : a ^ n = 1) :
    centralIdeleCharacter K χ (finiteIdeleInclusion K v a) = 1 := by
  obtain ⟨f, hf, hk⟩ := hs
  have he := scalar_finite_centralIdeleCharacter hχ v a f
  rw [hk _ (scalar_mem_localIntegral_of_pow_eq_one v hn a ha)] at he
  exact Units.ext (smul_left_injective ℂ hf (he.symm.trans (one_smul ℂ f).symm))

private theorem scalar_unitary_of_pow_eq_one {𝕜 : Type} [RCLike 𝕜] (hn : n ≠ 0)
    (x : 𝕜) (hx : x ^ n = 1) : Matrix.scalar (Fin r) x ∈ Matrix.unitaryGroup (Fin r) 𝕜 := by
  have hnorm : ‖x‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (by
    rw [← norm_pow, hx, norm_one, one_pow])
  have he : x * star x = 1 := by rw [RCLike.star_def, RCLike.mul_conj, hnorm]; simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.scalar_apply, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp
  exact funext fun _ => he

omit [CompactSpace (AdeleQuotient K)] in
omit [NumberField K] in
theorem scalar_mem_standardInfiniteCompact_of_pow_eq_one (hn : n ≠ 0)
    (x : (InfiniteAdeles K)ˣ) (hx : x ^ n = 1) : scalar x ∈ standardInfiniteCompact K r := by
  let e := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom
  have he : archimedeanGLCoordinates K r (scalar x) = scalar (Units.map e.toMonoidHom x) := by
    change Matrix.GeneralLinearGroup.map e (Matrix.GeneralLinearGroup.scalar (Fin r) x) = _
    rw [Matrix.GeneralLinearGroup.map_scalar]
    rfl
  have hp : (e x.val) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_one, map_one]
  rw [mem_standardInfiniteCompact_iff, he]
  constructor
  · intro w
    convert scalar_unitary_of_pow_eq_one (r := r) hn ((e x.val).1 w)
      (congrArg (fun y => y.1 w) hp) using 1
    ext i j
    change (Matrix.diagonal (fun _ : Fin r => e x.val) i j).1 w = _
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  · intro w
    convert scalar_unitary_of_pow_eq_one (r := r) hn ((e x.val).2 w)
      (congrArg (fun y => y.2 w) hp) using 1
    ext i j
    change (Matrix.diagonal (fun _ : Fin r => e x.val) i j).2 w = _
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

include hχ in
set_option maxHeartbeats 850000 in
theorem centralIdeleCharacter_infinite_torsion_of_spherical (hn : n ≠ 0)
    (hs : IsCuspidalRealizationSphericalAtInfinity S)
    (a : (InfiniteAdeles K)ˣ) (ha : a ^ n = 1) :
    centralIdeleCharacter K χ (infiniteIdelesInclusion K a) = 1 := by
  obtain ⟨f, hf, hk⟩ := hs
  let k : standardInfiniteCompact K (r + 1) := ⟨scalar a,
    scalar_mem_standardInfiniteCompact_of_pow_eq_one hn a ha⟩
  obtain ⟨x, hx⟩ : ∃ x, evaluate K (r + 1) (S.realization.toContinuous f) x ≠ 0 := by
    by_contra! h
    apply hf
    apply S.realization.toContinuous_injective
    rw [map_zero S.realization.toContinuous]
    apply toContinuousMap_injective K (r + 1)
    rw [LinearMap.map_zero (toContinuousMap K (r + 1))]
    ext x
    exact h x
  have he := S.realization.centralCharacter_evaluate χ hχ f (infiniteIdelesInclusion K a) x
  rw [(AdelicGL.scalar_commute K (r + 1) _ x).eq, AdelicGL.scalar_infiniteIdelesInclusion] at he
  have h := S.realization.evaluate_compactRepresentation k f x
  rw [hk] at h
  exact Units.ext (mul_right_cancel₀ hx (he.symm.trans (h.symm.trans (one_mul _).symm)))

include hχ in
theorem centralIdeleCharacter_local_torsion (hn : n ≠ 0)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S)
    (V : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ w ∉ V, ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w, S.realization.localRepresentation w k f = f)
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hV : ∀ w : V, ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion,
      kpTraceLocalCharacter w.val χ (e w.val) b.val = 1)
    (w : KTheory.NumberFieldPlace K) (a : (placeCompletion K w)ˣ) (ha : a ^ n = 1) :
    centralIdeleCharacter K χ (kpPlaceIdeleInclusion w a) = 1 := by
  cases w with
  | inl w =>
    rw [kpPlaceIdeleInclusion_inl]
    change (HeightOneSpectrum.adicAbv K w).Completionˣ at a
    change a ^ n = 1 at ha
    let b := Units.map (finitePlaceCompletionRingEquiv w).toMonoidHom a
    have hb : b ^ n = 1 := by unfold b; rw [← map_pow, ha, map_one]
    by_cases hw : w ∈ V
    · let c := Units.map (e w).toMonoidHom b
      have hc : c ∈ rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion := by
        rw [mem_rootsOfUnity]
        unfold c
        rw [← map_pow, hb, map_one]
      have h := hV ⟨w, hw⟩ ⟨c, hc⟩
      change centralIdeleCharacter K χ
        (finiteIdeleInclusion K w (Units.map (e w).symm.toMonoidHom c)) = 1 at h
      rwa [show Units.map (e w).symm.toMonoidHom c = b from
        Units.ext ((e w).symm_apply_apply b.val)] at h
    · exact centralIdeleCharacter_finite_torsion_of_spherical hχ w hn (hs w hw) b hb
  | inr w =>
    change (NumberField.InfinitePlace.Completion w)ˣ at a
    change a ^ n = 1 at ha
    refine (congrArg (centralIdeleCharacter K χ) (kpPlaceIdeleInclusion_inr w a)).trans ?_
    let b := Units.map (InfiniteAdeleRing.ofCompletion w) a
    have hb : b ^ n = 1 := by unfold b; rw [← map_pow, ha, map_one]
    have he : infiniteIdeleInclusion K w a = infiniteIdelesInclusion K b := Units.ext rfl
    rw [he]
    exact centralIdeleCharacter_infinite_torsion_of_spherical hχ hn hinf b hb

end Langlands.KazhdanPatterson
