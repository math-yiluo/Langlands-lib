import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-!
# Restriction of rational families along affine parameter maps

For an affine parameter map `θ₀ : ℂ^κ → ℂ^ι`, `θ₀(t)_i = c_i + ∑_k n_{ik} t_k` with integer
coefficients `n_{ik}`, the parameter characters satisfy `χ_{θ₀ t} = χ_c · (χ_t ∘ push)`,
where `push(x)_k = ∏_i x_i^{n_{ik}}`. Pulling regular functions and polynomial chart
numerators back along `χ ↦ χ_c · (χ ∘ push)` restricts a rational presentation `P` of a
family over `ℂ^ι` to a presentation over `ℂ^κ`, and the identity theorem for the entire
functions `t ↦ b(χ_t)` gives the density condition of `IsRestrictionOf`. Consequently, a
presentation regular at `θ₀ s` shows that the restricted family is holomorphic at `s`, with
the same value.
-/

noncomputable section

open scoped NNReal Topology

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Characters

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The value of the parameter character `χ_t` at `x`, as an exponential:
`χ_t(x) = exp(∑_i ord(x_i) · (-t_i log q))`. -/
theorem parameterCharacter_val (t : ι → ℂ) (x : ι → F.Carrierˣ) :
    letI := T.topology
    ((parameterCharacter T t x : ℂˣ) : ℂ) =
      Complex.exp (∑ i, (T.ord (x i : F.Carrier) : ℂ) *
        (-(t i) * (Real.log (T.residueCardinality : ℝ) : ℂ))) := by
  let := T.topology
  simpa only [parameterExponential, mul_assoc, mul_comm, mul_left_comm] using
    parameterCharacter_apply_eq T t x

/-- The order of a product of integer powers. -/
theorem ord_prod_zpow (x : ι → F.Carrierˣ) (m : ι → ℤ) :
    T.ord ((∏ i, x i ^ m i : F.Carrierˣ) : F.Carrier) = ∑ i, m i * T.ord (x i : F.Carrier) := by
  rw [← T.ordUnits_apply, map_prod, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, toAdd_zpow, T.ordUnits_apply, smul_eq_mul]

/-- The homomorphism `push : (F^×)^ι → (F^×)^κ`, `push(x)_k = ∏_i x_i^{n_{ik}}`. -/
def affinePush (n : ι → κ → ℤ) :
    letI := T.topology
    (ι → F.Carrierˣ) →ₜ* (κ → F.Carrierˣ) :=
  letI := T.topology
  letI := Langlands.NormalizedIntertwining.isTopologicalRing T
  { toFun := fun x k => ∏ i, x i ^ n i k
    map_one' := by
      funext k
      simp only [Pi.one_apply, one_zpow, Finset.prod_const_one]
    map_mul' := fun x y => by
      funext k
      simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    continuous_toFun := continuous_pi fun k => continuous_finsetProd _ fun i _ =>
      (continuous_zpow (n i k)).comp (continuous_apply i) }

omit [Fintype κ] in
theorem affinePush_apply (n : ι → κ → ℤ) (x : ι → F.Carrierˣ) (k : κ) :
    letI := T.topology
    affinePush T n x k = ∏ i, x i ^ n i k := rfl

omit [Fintype κ] in
/-- `push` maps the norm-one subgroup of `(F^×)^ι` into that of `(F^×)^κ`. -/
theorem affinePush_mem_commonNormKernel (n : ι → κ → ℤ) {x : ι → F.Carrierˣ}
    (hx : x ∈ commonNormKernel (parameterNorms T ι)) :
    letI := T.topology
    affinePush T n x ∈ commonNormKernel (parameterNorms T κ) := by
  let := T.topology
  rw [mem_commonNormKernel] at hx ⊢
  intro k
  change T.normalizedAbsUnits (∏ i, x i ^ n i k) = 1
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_zpow]
  have := hx i
  change T.normalizedAbsUnits (x i) = 1 at this
  rw [this, one_zpow]

/-- The map of parameter characters `χ ↦ χ_c · (χ ∘ push)`, which sends `χ_t` to
`χ_{θ₀ t}` for the affine map `θ₀(t)_i = c_i + ∑_k n_{ik} t_k`. -/
def affineCharacterMap (c : ι → ℂ) (n : ι → κ → ℤ) (χ : ParameterCharacter T κ) :
    ParameterCharacter T ι :=
  letI := T.topology
  ⟨parameterCharacter T c * χ.val.comp (affinePush T n),
    Subgroup.mul_mem _ (parameterCharacter_mem c) (by
      intro x hx
      change χ.val (affinePush T n x) = 1
      exact χ.property (affinePush_mem_commonNormKernel T n hx))⟩

omit [Fintype κ] in
theorem affineCharacterMap_val_apply (c : ι → ℂ) (n : ι → κ → ℤ) (χ : ParameterCharacter T κ)
    (x : ι → F.Carrierˣ) :
    letI := T.topology
    (affineCharacterMap T c n χ).val x = parameterCharacter T c x * χ.val (affinePush T n x) :=
  rfl

/-- `χ_c · (χ_t ∘ push) = χ_{θ₀ t}` for `θ₀(t)_i = c_i + ∑_k n_{ik} t_k`. -/
theorem affineCharacterMap_parameterPoint (c : ι → ℂ) (n : ι → κ → ℤ) (t : κ → ℂ) :
    affineCharacterMap T c n (parameterPoint T t) =
      parameterPoint T (fun i => c i + ∑ k, (n i k : ℂ) * t k) := by
  let := T.topology
  apply Subtype.ext
  ext x
  rw [affineCharacterMap_val_apply]
  change ((parameterCharacter T c x * parameterCharacter T t (affinePush T n x) : ℂˣ) : ℂ) =
    ((parameterCharacter T _ x : ℂˣ) : ℂ)
  rw [Units.val_mul, parameterCharacter_val, parameterCharacter_val, parameterCharacter_val,
    ← Complex.exp_add]
  congr 1
  set L : ℂ := (Real.log (T.residueCardinality : ℝ) : ℂ)
  simp only [affinePush_apply, ord_prod_zpow, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  have h1 : ∀ i, (T.ord (x i : F.Carrier) : ℂ) * (-(c i + ∑ k, (n i k : ℂ) * t k) * L) =
      (T.ord (x i : F.Carrier) : ℂ) * (-(c i) * L) +
        ∑ k, (n i k : ℂ) * (T.ord (x i : F.Carrier) : ℂ) * (-(t k) * L) := by
    intro i
    have h2 : ∑ k, (n i k : ℂ) * (T.ord (x i : F.Carrier) : ℂ) * (-(t k) * L) =
        (T.ord (x i : F.Carrier) : ℂ) * (-(∑ k, (n i k : ℂ) * t k) * L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
    Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ι))]

end Characters

section Regular

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pullback `b ↦ b ∘ Φ` of functions along a map `Φ` of parameter characters, as an
algebra homomorphism. -/
def characterPullback (Φ : ParameterCharacter T κ → ParameterCharacter T ι) :
    (ParameterCharacter T ι → ℂ) →ₐ[ℂ] (ParameterCharacter T κ → ℂ) :=
  AlgHom.pi fun χ => Pi.evalAlgHom ℂ (fun _ => ℂ) (Φ χ)

omit [Fintype ι] [Fintype κ] in
theorem characterPullback_apply (Φ : ParameterCharacter T κ → ParameterCharacter T ι)
    (f : ParameterCharacter T ι → ℂ) (χ : ParameterCharacter T κ) :
    characterPullback T Φ f χ = f (Φ χ) := rfl

omit [Fintype ι] [Fintype κ] in
/-- Pulling back along `Φ` preserves the Library's regular functions when every evaluation
`χ ↦ Φ(χ)(x)` is a constant multiple of an evaluation `χ ↦ χ(y)`. -/
theorem characterPullback_mem_regular (Φ : ParameterCharacter T κ → ParameterCharacter T ι)
    (hΦ : ∀ x : ι → F.Carrierˣ, ∃ (a : ℂ) (y : κ → F.Carrierˣ),
      ∀ χ : ParameterCharacter T κ, (((Φ χ).val x : ℂˣ) : ℂ) = a * ((χ.val y : ℂˣ) : ℂ))
    (b : RegularFunction T ι) :
    letI := T.topology
    characterPullback T Φ b.val ∈ unramifiedRegularFunctions (parameterNorms T κ) := by
  let := T.topology
  have hle : (unramifiedRegularFunctions (parameterNorms T ι)).map (characterPullback T Φ) ≤
      unramifiedRegularFunctions (parameterNorms T κ) := by
    rw [unramifiedRegularFunctions, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨a, y, h⟩ := hΦ x
    have hx : characterPullback T Φ (unramifiedEvaluation (parameterNorms T ι) x) =
        algebraMap ℂ _ a * unramifiedEvaluation (parameterNorms T κ) y := by
      funext χ
      rw [characterPullback_apply, Pi.mul_apply, Pi.algebraMap_apply]
      exact h χ
    rw [hx]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Algebra.subset_adjoin ⟨y, rfl⟩)
  exact hle (Subalgebra.mem_map.mpr ⟨b.val, b.property, rfl⟩)

/-- The pullback `χ ↦ b(χ_c · (χ ∘ push))` of a regular function along the affine map of
parameter characters. -/
def affineRegularPullback (c : ι → ℂ) (n : ι → κ → ℤ) (b : RegularFunction T ι) :
    RegularFunction T κ :=
  ⟨characterPullback T (affineCharacterMap T c n) b.val,
    characterPullback_mem_regular T _ (fun x => ⟨_, affinePush T n x, fun χ => by
      rw [affineCharacterMap_val_apply, Units.val_mul]⟩) b⟩

omit [Fintype κ] in
theorem affineRegularPullback_val (c : ι → ℂ) (n : ι → κ → ℤ) (b : RegularFunction T ι)
    (χ : ParameterCharacter T κ) :
    (affineRegularPullback T c n b).val χ = b.val (affineCharacterMap T c n χ) := rfl

theorem regularEval_affineRegularPullback (c : ι → ℂ) (n : ι → κ → ℤ)
    (b : RegularFunction T ι) (t : κ → ℂ) :
    regularEval T (affineRegularPullback T c n b) t =
      regularEval T b (fun i => c i + ∑ k, (n i k : ℂ) * t k) := by
  change b.val (affineCharacterMap T c n (parameterPoint T t)) = _
  rw [affineCharacterMap_parameterPoint]
  rfl

omit [Fintype κ] in
/-- Polynomial operator families on the compact chart pull back along the affine map of
parameter characters. -/
theorem isPolynomialOperatorOn_matrixAffinePullback {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : ι → ℂ) (n : ι → κ → ℤ)
    (A : ParameterCharacter T ι → V →ₗ[ℂ] W)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T ι)))
        (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
      (fun χ => A (affineCharacterMap T c n χ.val)) := by
  let := T.topology
  intro v
  obtain ⟨m, b, w, h⟩ := hA v
  exact ⟨m, fun i => affineRegularPullback T c n (b i), w,
    fun χ => h ⟨affineCharacterMap T c n χ.val, Set.mem_univ _⟩⟩

/-- The points where a regular function, nonzero at some parameter, does not vanish are
dense in `ℂ^κ` (identity theorem). -/
theorem dense_regularEval_ne_zero (b : RegularFunction T κ)
    (hb : ∃ s, regularEval T b s ≠ 0) : Dense {t | regularEval T b t ≠ 0} := by
  obtain ⟨s, hs⟩ := hb
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  by_contra hempty
  have hzero : regularEval T b =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU.mem_nhds hz] with t ht
    by_contra hne
    exact hempty ⟨t, ht, hne⟩
  exact hs ((analyticOnNhd_regularEval T b).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) hzero (Set.mem_univ s))

end Regular

section Restriction

variable {T}
variable {N : ℕ} {B B' : BlockShape N} {ι κ : Type} [Fintype ι] [Fintype κ]
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

namespace RationalFamily

/-- The restriction of a presentation `P` over `ℂ^ι` along an affine parameter map
`θ₀(t)_i = c_i + ∑_k n_{ik} t_k` along which `P` is somewhere regular: denominator and chart
numerator are pulled back along `χ ↦ χ_c · (χ ∘ push)`, and the numerator at `t` is that of
`P` at `θ₀ t`. -/
def affineRestrict (P : RationalFamily π π' θ θ') (θ₀ : (κ → ℂ) → ι → ℂ) (c : ι → ℂ)
    (n : ι → κ → ℤ) (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (hreg : ∃ s, P.IsRegularAt (θ₀ s)) :
    RationalFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t)) where
  den := affineRegularPullback T c n P.den
  den_ne_zero := by
    obtain ⟨s, hs⟩ := hreg
    exact ⟨s, by rw [regularEval_affineRegularPullback, ← hθ₀]; exact hs⟩
  chartNumerator χ := P.chartNumerator (affineCharacterMap T c n χ)
  chartNumerator_polynomial :=
    isPolynomialOperatorOn_matrixAffinePullback T c n P.chartNumerator P.chartNumerator_polynomial
  num t := P.num (θ₀ t)
  chart t f := by
    rw [P.chart, affineCharacterMap_parameterPoint, ← hθ₀]

theorem denAt_affineRestrict (P : RationalFamily π π' θ θ') (θ₀ : (κ → ℂ) → ι → ℂ)
    (c : ι → ℂ) (n : ι → κ → ℤ) (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (hreg : ∃ s, P.IsRegularAt (θ₀ s)) (t : κ → ℂ) :
    (P.affineRestrict θ₀ c n hθ₀ hreg).denAt t = P.denAt (θ₀ t) := by
  change regularEval T (affineRegularPullback T c n P.den) t = _
  rw [regularEval_affineRegularPullback, ← hθ₀]
  rfl

/-- The affine restriction of `P` is a restriction of `P` in the sense of `IsRestrictionOf`. -/
theorem isRestrictionOf_affineRestrict (P : RationalFamily π π' θ θ') (θ₀ : (κ → ℂ) → ι → ℂ)
    (c : ι → ℂ) (n : ι → κ → ℤ) (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (hreg : ∃ s, P.IsRegularAt (θ₀ s)) :
    IsRestrictionOf θ₀ P (P.affineRestrict θ₀ c n hθ₀ hreg) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [show θ₀ = fun t i => c i + ∑ k, (n i k : ℂ) * t k from funext hθ₀]
    exact continuous_pi fun i => continuous_const.add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
  · have hset : {t | P.denAt (θ₀ t) ≠ 0} =
        {t | regularEval T (P.affineRestrict θ₀ c n hθ₀ hreg).den t ≠ 0} := by
      ext t
      exact (not_congr (Eq.congr_left (P.denAt_affineRestrict θ₀ c n hθ₀ hreg t))).symm
    rw [hset]
    exact dense_regularEval_ne_zero T _ (P.affineRestrict θ₀ c n hθ₀ hreg).den_ne_zero
  · rw [denAt_affineRestrict]
    rfl

end RationalFamily

/-- A presentation regular at `θ₀ s`, for an affine parameter map `θ₀`, shows that the
restriction along `θ₀` of the family it presents is holomorphic at `s`. -/
theorem isHolomorphicAt_restricted_of_isRegularAt
    {IsPresentation : RationalFamily π π' θ θ' → Prop} {P : RationalFamily π π' θ θ'}
    (hP : IsPresentation P) (θ₀ : (κ → ℂ) → ι → ℂ) (c : ι → ℂ) (n : ι → κ → ℤ)
    (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k) {s : κ → ℂ}
    (hs : P.IsRegularAt (θ₀ s)) :
    IsHolomorphicAt (IsRestrictedPresentation IsPresentation θ₀) s :=
  ⟨P.affineRestrict θ₀ c n hθ₀ ⟨s, hs⟩,
    ⟨P, hP, P.isRestrictionOf_affineRestrict θ₀ c n hθ₀ ⟨s, hs⟩⟩, by
      rw [RationalFamily.IsRegularAt, RationalFamily.denAt_affineRestrict]
      exact hs⟩

/-- Under the hypotheses of `isHolomorphicAt_restricted_of_isRegularAt`, the value of `P` at
`θ₀ s` is a value at `s` of the restricted family. -/
theorem isValueAt_restricted_of_isRegularAt
    {IsPresentation : RationalFamily π π' θ θ' → Prop} {P : RationalFamily π π' θ θ'}
    (hP : IsPresentation P) (θ₀ : (κ → ℂ) → ι → ℂ) (c : ι → ℂ) (n : ι → κ → ℤ)
    (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k) {s : κ → ℂ}
    (hs : P.IsRegularAt (θ₀ s)) :
    IsValueAt (IsRestrictedPresentation IsPresentation θ₀) s (P.value (θ₀ s)) :=
  ⟨P.affineRestrict θ₀ c n hθ₀ ⟨s, hs⟩,
    ⟨P, hP, P.isRestrictionOf_affineRestrict θ₀ c n hθ₀ ⟨s, hs⟩⟩, by
      rw [RationalFamily.IsRegularAt, RationalFamily.denAt_affineRestrict]
      exact hs, by
      change (P.denAt (θ₀ s))⁻¹ • P.num (θ₀ s) =
        ((P.affineRestrict θ₀ c n hθ₀ ⟨s, hs⟩).denAt s)⁻¹ • P.num (θ₀ s)
      rw [RationalFamily.denAt_affineRestrict]⟩

end Restriction

end Langlands.NormalizedIntertwining
