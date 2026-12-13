import Langlands.BaseChange.Unitary.SimilitudePrincipalSeriesSatakeProof
import Langlands.BaseChange.Unitary.SimilitudeChartCoefficients
import Langlands.BaseChange.Unitary.SimilitudeNormDensity
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm
import Langlands.BaseChange.Unitary.SimilitudeRelativeProducts

/-! # Satake weights on hyperspecial cosets -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [T2Space S] {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The diagonal contribution, including the square root of the modulus. -/
def diagonalWeight (χ : C.UnramifiedCharacter) (t : C.T) : ℂ :=
  (χ.val t : ℂ) * (Real.sqrt (C.borelModulus t) : ℂ)

theorem diagonalWeight_congr (χ : C.UnramifiedCharacter) {t s : C.T}
    (h : (t⁻¹ * s).val ∈ C.K.subgroup) : C.diagonalWeight χ t = C.diagonalWeight χ s := by
  have he : χ.val (t⁻¹ * s) = 1 := χ.property _ h
  have hm := C.borelModulus_mul_of_mem_K t h
  rw [mul_inv_cancel_left] at hm
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  unfold diagonalWeight
  rw [hm, he]

private theorem exists_decomposition (q : C.G ⧸ C.K.subgroup) :
    ∃ t : C.T, ∃ u : C.N, ((t.val * u.val : C.G) : C.G ⧸ C.K.subgroup) = q := by
  obtain ⟨k, hk, hgk⟩ := C.exists_mul_mem_B q.out
  obtain ⟨t, u, he⟩ := (C.mem_B_iff _).mp hgk
  exact ⟨t, u, by rw [he, QuotientGroup.mk_mul_of_mem _ hk, QuotientGroup.out_eq']⟩

/-- Evaluation of the diagonal contribution on the right hyperspecial coset. -/
def satakeWeight (χ : C.UnramifiedCharacter) (g : C.G) : ℂ :=
  C.diagonalWeight χ (C.exists_decomposition g).choose

theorem satakeWeight_mul_right (χ : C.UnramifiedCharacter) (g : C.G) {k : C.G}
    (hk : k ∈ C.K.subgroup) : C.satakeWeight χ (g * k) = C.satakeWeight χ g := by
  exact congrArg (fun q : C.G ⧸ C.K.subgroup => C.diagonalWeight χ (C.exists_decomposition q).choose)
    (QuotientGroup.mk_mul_of_mem g hk)

theorem satakeWeight_torus_radical (h2 : IsUnit (2 : S)) (χ : C.UnramifiedCharacter)
    (t : C.T) (u : C.N) : C.satakeWeight χ (t.val * u.val) = C.diagonalWeight χ t := by
  let q : C.G ⧸ C.K.subgroup := QuotientGroup.mk (t.val * u.val)
  let s := (C.exists_decomposition q).choose
  obtain ⟨v,hv⟩ := (C.exists_decomposition q).choose_spec
  have hk : (s.val * v.val)⁻¹ * (t.val * u.val) ∈ C.K.subgroup := QuotientGroup.eq.mp hv
  let B := C.principalSeriesBorel.borel
  let p := (B.sectionM s * B.sectionU v)⁻¹ * (B.sectionM t * B.sectionU u)
  have hm := (C.principalSeriesBorel_isIwasawa h2).projection_mem p hk
  have he : B.projection p = s⁻¹ * t := by
    have hm (a : C.T) (b : C.N) : B.projection (B.sectionM a * B.sectionU b) = a :=
      (map_mul B.projection _ _).trans
        ((congrArg₂ (· * ·) (B.projection_sectionM a) (B.projection_sectionU b)).trans (mul_one _))
    unfold p
    rw [map_mul, map_inv, hm, hm]
    rfl
  change (B.projection p).val ∈ C.K.subgroup at hm
  rw [he] at hm
  exact C.diagonalWeight_congr χ hm

theorem satakeWeight_continuous (χ : C.UnramifiedCharacter) : Continuous (C.satakeWeight χ) :=
  (isLocallyConstant_of_mul_right_invariant C.K.subgroup C.K.openSubgroup.isOpen _
    (fun g _ hk => C.satakeWeight_mul_right χ g hk)).continuous

theorem integrable_mul_satakeWeight (χ : C.UnramifiedCharacter) (f : SchwartzBruhat C.G) :
    Integrable (fun g => f g * C.satakeWeight χ g) C.normalizedHaar := by
  have : C.normalizedHaar.IsHaarMeasure := by unfold normalizedHaar; infer_instance
  exact (f.continuous.mul (C.satakeWeight_continuous χ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_support f)
      (fun _ hg => (mul_ne_zero_iff.mp hg).1))

theorem satakeTransform_eq_integral_weight (h2 : IsUnit (2 : S)) (χ : C.UnramifiedCharacter)
    (f : biInvariant C.K.subgroup C.K.subgroup) :
    C.satakeTransform f.val χ.val = ∫ g, f.val g * C.satakeWeight χ g ∂C.normalizedHaar := by
  symm
  refine (C.integral_eq_torus_radical h2 (C.integrable_mul_satakeWeight χ f.val) ?_).trans ?_
  · intro k g
    rw [f.property.2 k, C.satakeWeight_mul_right χ g k.property]
  · unfold satakeTransform
    apply integral_congr_ae
    filter_upwards with t
    simp only [C.satakeWeight_torus_radical h2, diagonalWeight, integral_mul_const, mul_assoc]

private theorem half_eq (t : C.T) :
    (C.principalSeriesBorel.borel.halfModulus t : ℂ) = (Real.sqrt (C.borelModulus t) : ℂ) := by
  refine (C.principalSeriesBorel.borel.halfModulus_apply t).trans ?_
  rw [Real.coe_sqrt]
  exact congrArg (fun x : NNReal => (Real.sqrt x : ℂ)) (C.principalSeriesBorel_modulus t)

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

def normCharacter (χ : D.base.UnramifiedCharacter) : D.upper.UnramifiedCharacter :=
  ⟨χ.val.comp D.torusNorm, fun t ht => χ.property _ (D.torusNorm_mem_K (t := t) ht)⟩

theorem diagonalWeight_norm (χ : D.base.UnramifiedCharacter) (t : D.upper.T) :
    D.upper.diagonalWeight (D.normCharacter χ) t = D.base.diagonalWeight χ (D.torusNorm t) := by
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) (D.halfModulus_torusNorm t)
  have he := (D.upper.half_eq t).symm.trans (h.trans (D.base.half_eq (D.torusNorm t)))
  exact congrArg (fun z : ℂ => (χ.val (D.torusNorm t) : ℂ) * z) he

end UnramifiedSimilitudeDatum

namespace RelativeProduct

variable {I : Type*} [Fintype I] {S : I → Type*} [∀ i, CommRing (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, IsTopologicalRing (S i)] [∀ i, T2Space (S i)]
    {n : ℕ} [NeZero n] (C : ∀ i, SimilitudeModel (S i) n)
    (χ : ∀ i, (C i).UnramifiedCharacter)

/-- The product of normalized Iwasawa weights. -/
def productWeight (g : ∀ i, (C i).G) : ℂ := ∏ i, (C i).satakeWeight (χ i) (g i)

theorem productWeight_right (g k : ∀ i, (C i).G)
    (hk : k ∈ Subgroup.pi Set.univ (fun i => (C i).K.subgroup)) :
    productWeight C χ (g * k) = productWeight C χ g :=
  Finset.prod_congr rfl fun i _ => (C i).satakeWeight_mul_right (χ i) (g i) (hk i (Set.mem_univ _))

/-- A single integral evaluates a finite sum of products of Satake transforms. -/
theorem productWeight_integral (h2 : ∀ i, IsUnit (2 : S i))
    {m : ℕ} (a : Fin m → ∀ i, biInvariant (C i).K.subgroup (C i).K.subgroup)
    (f : SchwartzBruhat (∀ i, (C i).G))
    (hf : f = ∑ j, SchwartzBruhat.piTensor fun i => (a j i).val) :
    (∫ g, f g * productWeight C χ g ∂Measure.pi (fun i => (C i).normalizedHaar)) =
      ∑ j, ∏ i, (C i).satakeTransform (a j i).val (χ i).val := by
  have (i : I) : SecondCountableTopology (C i).G := (C i).secondCountableTopology_G
  have (i : I) : (C i).normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar
    infer_instance
  let w (j : Fin m) (g : ∀ i, (C i).G) := ∏ i, (a j i).val (g i) * (C i).satakeWeight (χ i) (g i)
  have he (g) : f g * productWeight C χ g = ∑ j, w j g := by
    let ev : SchwartzBruhat (∀ i, (C i).G) →ₗ[ℂ] ℂ :=
      ⟨⟨fun f => f g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change ev f * _ = _
    rw [hf, map_sum, Finset.sum_mul]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SchwartzBruhat.piTensor_apply,
      productWeight, w, Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine (integral_fintype_prod_eq_prod (fun i g => (a j i).val g * (C i).satakeWeight (χ i) g)).trans ?_
    exact Finset.prod_congr rfl fun i _ => ((C i).satakeTransform_eq_integral_weight
      (h2 i) (χ i) (a j i)).symm
  · intro j _
    exact Integrable.fintype_prod_dep (f := fun i g => (a j i).val g * (C i).satakeWeight (χ i) g)
      (fun i => (C i).integrable_mul_satakeWeight (χ i) (a j i).val)

end RelativeProduct

end Langlands.BaseChange.Unitary
