import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.MathlibBase

/-!
# Degree-one places of the field factors of `E' ⊗_E E'`

Let `E'/E` be an extension of number fields. The algebra `E' ⊗_E E'` is reduced and finite over
`E`, hence a finite product of number fields `K_I`, indexed by its maximal ideals `I`
(`FactorIndex`, `Factor`), with the two embeddings `inl`, `inr : E' → K_I`. The module shows
that, at every finite place `v` of `E` outside a finite set (the places containing a nonzero
integer `d`, `exists_conductor`), the places of inertia degree one of the `K_I` above `v`
correspond bijectively to the pairs of places of inertia degree one of `E'` above `v`, a place
`u` of `K_I` going to its restrictions along `inl` and `inr` (`placePairEquiv`). Both sides are
identified with algebra maps to the residue field of `v`: the places of inertia degree one above
`v` with the `𝓞_E`-algebra maps to `𝓞_E / v` (`degreeOneEquiv`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.DegreeOnePairs

open IsDedekindDomain NumberField Langlands.Global.AdelicFunctoriality
open scoped NumberField TensorProduct

section Residue

variable {F : Type*} {K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] (v : HeightOneSpectrum (𝓞 F))

/-- The kernel of an algebra map from `𝓞 K` to the residue field of `v`, a height-one prime. -/
def kernelPlace (φ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) : HeightOneSpectrum (𝓞 K) where
  asIdeal := RingHom.ker φ
  isPrime := RingHom.ker_isPrime φ
  ne_bot := by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    have hmem : algebraMap (𝓞 F) (𝓞 K) r ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    rw [h, Ideal.mem_bot] at hmem
    exact hr0 (NumberField.RingOfIntegers.algebraMap.injective F K
      (hmem.trans (map_zero _).symm))

omit [NumberField F] [NumberField K] in
theorem kernelPlace_liesOver (φ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) :
    (kernelPlace v φ).asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  change r ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 K) r ∈ RingHom.ker φ
  rw [RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]

omit [NumberField F] [NumberField K] in
/-- Every element of `𝓞 K` is congruent, modulo the kernel of an algebra map to the residue
field of `v`, to an element of `𝓞 F`. -/
theorem exists_sub_mem_ker (φ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) (x : 𝓞 K) :
    ∃ r : 𝓞 F, x - algebraMap (𝓞 F) (𝓞 K) r ∈ RingHom.ker φ := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ x)
  refine ⟨r, ?_⟩
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hr, sub_self]

theorem kernelPlace_inertiaDeg (φ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) :
    (kernelPlace v φ).asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have := kernelPlace_liesOver v φ
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal (kernelPlace v φ).asIdeal]
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let : Field (𝓞 K ⧸ (kernelPlace v φ).asIdeal) := Ideal.Quotient.field _
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨FaithfulSMul.algebraMap_injective _ _, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := exists_sub_mem_ker v φ x
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq]
  rw [← neg_mem_iff, neg_sub]
  exact hr

omit [NumberField F] [NumberField K] in
/-- Two algebra maps from `𝓞 K` to the residue field of `v` with the same kernel agree. -/
theorem algHom_eq_of_ker_eq (φ ψ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal)
    (h : RingHom.ker φ = RingHom.ker ψ) : φ = ψ := by
  apply AlgHom.ext
  intro x
  obtain ⟨r, hr⟩ := exists_sub_mem_ker v φ x
  have hr' : x - algebraMap (𝓞 F) (𝓞 K) r ∈ RingHom.ker ψ := h ▸ hr
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hr hr'
  rw [hr, hr', AlgHom.commutes, AlgHom.commutes]

/-- At a place `u` above `v` of inertia degree one, the residue field of `v` maps
bijectively onto that of `u`. -/
theorem bijective_algebraMap_residue (u : FinitePlacesAbove K v)
    (hu : u.1.asIdeal.inertiaDeg (𝓞 F) = 1) :
    Function.Bijective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 K ⧸ u.1.asIdeal)) := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal u.1.asIdeal] at hu
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let : Field (𝓞 K ⧸ u.1.asIdeal) := Ideal.Quotient.field _
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hu

/-- The algebra map from `𝓞 K` to the residue field of `v` attached to a place `u` above `v` of
inertia degree one: reduction modulo `u`, followed by the inverse of the isomorphism of residue
fields. -/
def placeHom (u : FinitePlacesAbove K v) (hu : u.1.asIdeal.inertiaDeg (𝓞 F) = 1) :
    𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal :=
  ((AlgEquiv.ofBijective (Algebra.ofId (𝓞 F ⧸ v.asIdeal) (𝓞 K ⧸ u.1.asIdeal))
    (bijective_algebraMap_residue v u hu)).symm.toAlgHom.restrictScalars (𝓞 F)).comp
    (Ideal.Quotient.mkₐ (𝓞 F) u.1.asIdeal)

theorem ker_placeHom (u : FinitePlacesAbove K v) (hu : u.1.asIdeal.inertiaDeg (𝓞 F) = 1) :
    RingHom.ker (placeHom v u hu) = u.1.asIdeal := by
  ext x
  simp [placeHom, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- The places above `v` of inertia degree one correspond to the algebra maps from `𝓞 K` to the
residue field of `v`, through their kernels. -/
def degreeOneEquiv : (𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) ≃
    {u : FinitePlacesAbove K v // u.1.asIdeal.inertiaDeg (𝓞 F) = 1} where
  toFun φ := ⟨⟨kernelPlace v φ, kernelPlace_liesOver v φ⟩, kernelPlace_inertiaDeg v φ⟩
  invFun u := placeHom v u.1 u.2
  left_inv _ := algHom_eq_of_ker_eq v _ _ (ker_placeHom v _ _)
  right_inv u := Subtype.ext (Subtype.ext (HeightOneSpectrum.ext (ker_placeHom v u.1 u.2)))

@[simp]
theorem degreeOneEquiv_apply_asIdeal (φ : 𝓞 K →ₐ[𝓞 F] 𝓞 F ⧸ v.asIdeal) :
    (degreeOneEquiv v φ).1.1.asIdeal = RingHom.ker φ := rfl

theorem ker_degreeOneEquiv_symm
    (u : {u : FinitePlacesAbove K v // u.1.asIdeal.inertiaDeg (𝓞 F) = 1}) :
    RingHom.ker ((degreeOneEquiv v).symm u) = u.1.1.asIdeal := by
  conv_rhs => rw [← (degreeOneEquiv v).apply_symm_apply u]
  rfl

end Residue

section Extension

variable {R C D κ : Type*} [CommRing R] [CommRing C] [CommRing D] [Field κ]
  [Algebra R C] [Algebra R D] [Algebra R κ]

/-- Let `τ : C → D` be an injective algebra map and `c ∈ C` an element such that `τ c * y` lies in
the image of `τ` for every `y ∈ D`. If no algebra map `C → κ` to a field vanishes at `c`, then
restriction along `τ` is a bijection from the algebra maps `D → κ` to the algebra maps
`C → κ`. -/
theorem bijective_comp_of_conductor (τ : C →ₐ[R] D) (hτ : Function.Injective τ) (c : C)
    (hc : ∀ y : D, ∃ x : C, τ x = τ c * y) (hρ : ∀ ρ : C →ₐ[R] κ, ρ c ≠ 0) :
    Function.Bijective fun φ : D →ₐ[R] κ => φ.comp τ := by
  classical
  refine ⟨fun φ₁ φ₂ h => ?_, fun ρ => ?_⟩
  · apply AlgHom.ext
    intro y
    obtain ⟨x, hx⟩ := hc y
    have h₁ : (φ₁.comp τ) x = φ₁ (τ c) * φ₁ y := by
      rw [AlgHom.comp_apply, hx, map_mul]
    have h₂ : (φ₂.comp τ) x = φ₂ (τ c) * φ₂ y := by
      rw [AlgHom.comp_apply, hx, map_mul]
    have hc₁ : φ₁ (τ c) = φ₂ (τ c) := congrArg (fun g : C →ₐ[R] κ => g c) h
    have hne : φ₁ (τ c) ≠ 0 := hρ (φ₁.comp τ)
    simp only at h
    rw [h, h₂, ← hc₁] at h₁
    exact (mul_left_cancel₀ hne h₁).symm
  · choose x hx using hc
    let f : D → κ := fun y => ρ (x y) * (ρ c)⁻¹
    have hne : ρ c ≠ 0 := hρ ρ
    have key : ∀ (y : D) (z w : C), τ z = τ w * y → f y * ρ w = ρ z := by
      intro y z w h
      have hcz : c * z = w * x y := by
        apply hτ
        rw [map_mul, map_mul, h, hx]
        ring
      have := congrArg ρ hcz
      rw [map_mul, map_mul] at this
      simp only [f]
      field_simp
      rw [this]
      ring
    have hf1 : f 1 = 1 := by
      have := key 1 c c (by rw [mul_one])
      exact (mul_left_eq_self₀.mp this).resolve_right hne
    have hfmul : ∀ y₁ y₂, f (y₁ * y₂) = f y₁ * f y₂ := by
      intro y₁ y₂
      have h12 := key (y₁ * y₂) (x y₁ * x y₂) (c * c) (by rw [map_mul, map_mul, hx, hx]; ring)
      have h1 := key y₁ (x y₁) c (hx y₁)
      have h2 := key y₂ (x y₂) c (hx y₂)
      rw [map_mul, map_mul, ← h1, ← h2] at h12
      have hcc : ρ c * ρ c ≠ 0 := mul_ne_zero hne hne
      apply mul_right_cancel₀ hcc
      rw [h12]
      ring
    have hfadd : ∀ y₁ y₂, f (y₁ + y₂) = f y₁ + f y₂ := by
      intro y₁ y₂
      have h12 := key (y₁ + y₂) (x y₁ + x y₂) c (by rw [map_add, hx, hx]; ring)
      have h1 := key y₁ (x y₁) c (hx y₁)
      have h2 := key y₂ (x y₂) c (hx y₂)
      rw [map_add, ← h1, ← h2, ← add_mul] at h12
      exact mul_right_cancel₀ hne h12
    have hf0 : f 0 = 0 := by
      have := key 0 0 c (by rw [map_zero, mul_zero])
      rw [map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hne
    have hfalg : ∀ r : R, f (algebraMap R D r) = algebraMap R κ r := by
      intro r
      have := key (algebraMap R D r) (c * algebraMap R C r) c (by rw [map_mul, AlgHom.commutes])
      rw [map_mul, AlgHom.commutes, mul_comm (ρ c)] at this
      exact mul_right_cancel₀ hne this
    let φ : D →ₐ[R] κ :=
      { toFun := f
        map_one' := hf1
        map_mul' := hfmul
        map_zero' := hf0
        map_add' := hfadd
        commutes' := hfalg }
    refine ⟨φ, ?_⟩
    apply AlgHom.ext
    intro z
    have := key (τ z) (c * z) c (by rw [map_mul])
    rw [map_mul, mul_comm (ρ c)] at this
    exact mul_right_cancel₀ hne this

end Extension

section Pi

variable {R κ ι : Type*} [CommRing R] [Field κ] [Algebra R κ] [DecidableEq ι] [Fintype ι]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

/-- An algebra map from a finite product of rings to a field factors through one coordinate,
which is unique. -/
theorem bijective_comp_evalAlgHom :
    Function.Bijective fun x : Σ i, D i →ₐ[R] κ => x.2.comp (Pi.evalAlgHom R D x.1) := by
  refine ⟨fun ⟨i, φ⟩ ⟨j, ψ⟩ h => ?_, fun Φ => ?_⟩
  · simp only at h
    have hij : i = j := by
      by_contra hne
      have := congrArg (fun f => f (Pi.single i 1)) h
      simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_same, map_one] at this
      rw [Pi.single_eq_of_ne (Ne.symm hne), map_zero] at this
      exact one_ne_zero this
    subst hij
    have hφψ : φ = ψ := by
      apply AlgHom.ext
      intro z
      have := congrArg (fun f => f (Pi.single i z)) h
      simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_same] using this
    rw [hφψ]
  · have hidem : ∀ i, Φ (Pi.single i 1) = 0 ∨ Φ (Pi.single i 1) = 1 := by
      intro i
      have h : Φ (Pi.single i 1) * Φ (Pi.single i 1) = Φ (Pi.single i 1) := by
        rw [← map_mul, ← Pi.single_mul, mul_one]
      rcases mul_eq_zero.mp (show Φ (Pi.single i 1) * (Φ (Pi.single i 1) - 1) = 0 by
        rw [mul_sub, h, mul_one, sub_self]) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsum : ∑ i, Φ (Pi.single i 1) = 1 := by
      rw [← map_sum, Finset.univ_sum_single]
      exact map_one Φ
    obtain ⟨i, hi⟩ : ∃ i, Φ (Pi.single i 1) = 1 := by
      by_contra hne
      push Not at hne
      have : ∑ i, Φ (Pi.single i 1) = 0 :=
        Finset.sum_eq_zero fun i _ => (hidem i).resolve_right (hne i)
      rw [hsum] at this
      exact one_ne_zero this
    let φ : D i →ₐ[R] κ :=
      { toFun := fun z => Φ (Pi.single i z)
        map_one' := hi
        map_mul' := fun z w => by rw [Pi.single_mul, map_mul]
        map_zero' := by rw [Pi.single_zero, map_zero]
        map_add' := fun z w => by rw [Pi.single_add, map_add]
        commutes' := fun r => by
          have : (Pi.single i (algebraMap R (D i) r) : ∀ j, D j) =
              algebraMap R (∀ j, D j) r * Pi.single i 1 := by
            ext j
            by_cases hj : j = i
            · subst hj
              simp
            · simp [Pi.single_eq_of_ne hj]
          change Φ _ = _
          rw [this, map_mul, hi, mul_one, AlgHom.commutes] }
    refine ⟨⟨i, φ⟩, ?_⟩
    apply AlgHom.ext
    intro y
    simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply]
    change Φ (Pi.single i (y i)) = Φ y
    have : (Pi.single i (y i) : ∀ j, D j) = y * Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    rw [this, map_mul, hi, mul_one]

end Pi

section Square

variable (E : Type*) (E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E']

/-- The tensor square of a separable extension is reduced. -/
theorem isReduced_tensorSquare : IsReduced (E' ⊗[E] E') := by
  have : Algebra.FormallyUnramified E E' := Algebra.FormallyUnramified.of_isSeparable E E'
  exact Algebra.FormallyUnramified.isReduced_of_field E' _

theorem isArtinianRing_tensorSquare : IsArtinianRing (E' ⊗[E] E') :=
  IsArtinianRing.of_finite E _

/-- The maximal ideals of `E' ⊗[E] E'`, which index its field factors. -/
abbrev FactorIndex : Type _ := MaximalSpectrum (E' ⊗[E] E')

noncomputable instance : Fintype (FactorIndex E E') :=
  have := isArtinianRing_tensorSquare E E'
  Fintype.ofFinite _

/-- The field factor of `E' ⊗[E] E'` at a maximal ideal. -/
def Factor (I : FactorIndex E E') : Type _ := (E' ⊗[E] E') ⧸ I.asIdeal

instance (I : FactorIndex E E') : Field (Factor E E' I) :=
  have := I.isMaximal
  Ideal.Quotient.field _

instance (I : FactorIndex E E') : Algebra E (Factor E E' I) :=
  inferInstanceAs (Algebra E ((E' ⊗[E] E') ⧸ I.asIdeal))

instance (I : FactorIndex E E') : Module.Finite E (Factor E E' I) :=
  inferInstanceAs (Module.Finite E ((E' ⊗[E] E') ⧸ I.asIdeal))

instance (I : FactorIndex E E') : NumberField (Factor E E' I) :=
  NumberField.of_module_finite E _

variable {E E'}

/-- The first embedding `a ↦ a ⊗ 1` of `E'` into a field factor. -/
def inl (I : FactorIndex E E') : E' →ₐ[E] Factor E E' I :=
  (Ideal.Quotient.mkₐ E I.asIdeal).comp Algebra.TensorProduct.includeLeft

/-- The second embedding `b ↦ 1 ⊗ b` of `E'` into a field factor. -/
def inr (I : FactorIndex E E') : E' →ₐ[E] Factor E E' I :=
  (Ideal.Quotient.mkₐ E I.asIdeal).comp Algebra.TensorProduct.includeRight

/-- The map `𝓞 E' ⊗[𝓞 E] 𝓞 E' → ∏_I 𝓞 K_I`, `a ⊗ b ↦ (a ⊗ b)_I`. -/
def tau : 𝓞 E' ⊗[𝓞 E] 𝓞 E' →ₐ[𝓞 E] ∀ I : FactorIndex E E', 𝓞 (Factor E E' I) :=
  Algebra.TensorProduct.productMap
    (AlgHom.pi fun I => RingOfIntegers.mapAlgHom (inl I))
    (AlgHom.pi fun I => RingOfIntegers.mapAlgHom (inr I))

omit [NumberField E] [NumberField E'] in
theorem tau_tmul (a b : 𝓞 E') (I : FactorIndex E E') :
    ((tau (a ⊗ₜ[𝓞 E] b) I : 𝓞 (Factor E E' I)) : Factor E E' I) =
      Ideal.Quotient.mk I.asIdeal ((a : E') ⊗ₜ[E] (b : E')) := by
  change Ideal.Quotient.mk I.asIdeal ((a : E') ⊗ₜ[E] (1 : E')) *
    Ideal.Quotient.mk I.asIdeal ((1 : E') ⊗ₜ[E] (b : E')) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]


attribute [local instance] isReduced_tensorSquare isArtinianRing_tensorSquare

/-- The natural map `𝓞 E' ⊗[𝓞 E] 𝓞 E' → E' ⊗[E] E'`. -/
def integralTensorMap : 𝓞 E' ⊗[𝓞 E] 𝓞 E' →ₐ[𝓞 E] E' ⊗[E] E' :=
  Algebra.TensorProduct.productMap
    (((Algebra.TensorProduct.includeLeft (S := E)).restrictScalars (𝓞 E)).comp
      (IsScalarTower.toAlgHom (𝓞 E) (𝓞 E') E'))
    ((Algebra.TensorProduct.includeRight.restrictScalars (𝓞 E)).comp
      (IsScalarTower.toAlgHom (𝓞 E) (𝓞 E') E'))

omit [NumberField E] [NumberField E'] in
theorem integralTensorMap_tmul (a b : 𝓞 E') :
    integralTensorMap (a ⊗ₜ[𝓞 E] b) = (a : E') ⊗ₜ[E] (b : E') := by
  change ((a : E') ⊗ₜ[E] (1 : E')) * ((1 : E') ⊗ₜ[E] (b : E')) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit [NumberField E'] in
/-- The natural map `𝓞 E' ⊗[𝓞 E] 𝓞 E' → E' ⊗[E] E'` is injective, by flatness. -/
theorem integralTensorMap_injective :
    Function.Injective (integralTensorMap (E := E) (E' := E')) := by
  let f : 𝓞 E' →ₗ[𝓞 E] E' := (IsScalarTower.toAlgHom (𝓞 E) (𝓞 E') E').toLinearMap
  have hf : Function.Injective f := RingOfIntegers.coe_injective
  have hmap : Function.Injective (TensorProduct.map f f) :=
    TensorProduct.map_injective_of_flat_flat f f hf hf
  let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors (𝓞 E)) E E' E'
  have heq : ⇑(integralTensorMap (E := E) (E' := E')) = e.symm ∘ TensorProduct.map f f := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [integralTensorMap_tmul, Function.comp_apply, TensorProduct.map_tmul]
      rfl
    | add x y hx hy =>
      rw [map_add, hx, hy, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        map_add, map_add]
  rw [heq]
  exact e.symm.injective.comp hmap

/-- The decomposition `E' ⊗[E] E' → ∏_I K_I` into the field factors. -/
def toFactors : E' ⊗[E] E' →+* ∀ I : FactorIndex E E', Factor E E' I :=
  RingHom.pi fun I => Ideal.Quotient.mk I.asIdeal

theorem toFactors_bijective : Function.Bijective (toFactors (E := E) (E' := E')) := by
  have h : ∀ x, toFactors x = IsArtinianRing.equivPi (E' ⊗[E] E') x := fun x => rfl
  exact ⟨fun x y hxy => (IsArtinianRing.equivPi _).injective (by rw [← h, ← h, hxy]),
    fun y => ⟨(IsArtinianRing.equivPi _).symm y,
      (h _).trans ((IsArtinianRing.equivPi _).apply_symm_apply y)⟩⟩

/-- The coordinatewise inclusion `∏_I 𝓞 K_I → ∏_I K_I`. -/
def valPi : (∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) →+* ∀ I : FactorIndex E E', Factor E E' I :=
  RingHom.pi fun I => (algebraMap (𝓞 (Factor E E' I)) (Factor E E' I)).comp (Pi.evalRingHom _ I)

omit [NumberField E] [NumberField E'] in
theorem valPi_injective : Function.Injective (valPi (E := E) (E' := E')) := by
  intro x y h
  funext I
  exact RingOfIntegers.coe_injective (congrFun h I)

omit [NumberField E] [NumberField E'] in
theorem valPi_tau (x : 𝓞 E' ⊗[𝓞 E] 𝓞 E') :
    valPi (tau x) = toFactors (integralTensorMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    funext I
    rw [integralTensorMap_tmul]
    exact tau_tmul a b I
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem tau_injective : Function.Injective (tau (E := E) (E' := E')) := by
  intro x y h
  apply integralTensorMap_injective
  apply toFactors_bijective.1
  rw [← valPi_tau, ← valPi_tau, h]

/-- Every element of a number field has a nonzero integer multiple in its ring of integers. -/
theorem exists_intCast_mul_eq (K : Type*) [Field K] [NumberField K] (a : K) :
    ∃ (m : ℤ) (b : 𝓞 K), m ≠ 0 ∧ (b : K) = m * a := by
  obtain ⟨⟨b, ⟨_, m, hm, rfl⟩⟩, h⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) a
  refine ⟨m, b, nonZeroDivisors.ne_zero hm, ?_⟩
  rw [show (b : K) = a * ((algebraMap ℤ (𝓞 K) m : 𝓞 K) : K) from h.symm, mul_comm]
  simp

omit [NumberField E] in
theorem exists_valPi_tau_eq (z : E' ⊗[E] E') : ∃ d : ℤ, d ≠ 0 ∧ ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E',
    valPi (tau x) = toFactors ((d : E' ⊗[E] E') * z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨ma, a', hma, ha⟩ := exists_intCast_mul_eq E' a
    obtain ⟨mb, b', hmb, hb⟩ := exists_intCast_mul_eq E' b
    refine ⟨ma * mb, mul_ne_zero hma hmb, a' ⊗ₜ b', ?_⟩
    rw [valPi_tau, integralTensorMap_tmul, ha, hb]
    congr 1
    have h1 : ((ma : E') : E') ⊗ₜ[E] (1 : E') = (ma : E' ⊗[E] E') := by
      rw [← Algebra.TensorProduct.includeLeft_apply (S := E), map_intCast]
    have h2 : (1 : E') ⊗ₜ[E] ((mb : E') : E') = (mb : E' ⊗[E] E') := by
      rw [← Algebra.TensorProduct.includeRight_apply, map_intCast]
    rw [Int.cast_mul, ← h1, ← h2, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂⟩ := h₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, (d₂ : 𝓞 E' ⊗[𝓞 E] 𝓞 E') * x₁ + (d₁ : _) * x₂, ?_⟩
    rw [show ((d₁ * d₂ : ℤ) : E' ⊗[E] E') * (z₁ + z₂) =
        (d₂ : E' ⊗[E] E') * ((d₁ : E' ⊗[E] E') * z₁) + (d₁ : _) * ((d₂ : _) * z₂) by
      push_cast; ring]
    simp only [map_add, map_mul, map_intCast, hx₁, hx₂]

/-- There is a nonzero integer `d` with `d • ∏_I 𝓞 K_I` contained in the image of
`𝓞 E' ⊗[𝓞 E] 𝓞 E'`. -/
theorem exists_conductor : ∃ d : ℤ, d ≠ 0 ∧ ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I),
    ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y := by
  classical
  have step : ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I), ∃ d : ℤ, d ≠ 0 ∧
      ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y := by
    intro y
    obtain ⟨z, hz⟩ := toFactors_bijective.2 (valPi y)
    obtain ⟨d, hd, x, hx⟩ := exists_valPi_tau_eq z
    refine ⟨d, hd, x, valPi_injective ?_⟩
    rw [hx, map_mul, map_mul, map_intCast, map_intCast, hz]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := ∀ I : FactorIndex E E', 𝓞 (Factor E E' I))
  choose d hd x hx using step
  refine ⟨∏ y ∈ s, d y, Finset.prod_ne_zero_iff.mpr fun y _ => hd y, fun y => ?_⟩
  have hy : y ∈ Submodule.span ℤ (s : Set (∀ I : FactorIndex E E', 𝓞 (Factor E E' I))) :=
    hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    refine ⟨((∏ y ∈ s.erase z, d y : ℤ) : 𝓞 E' ⊗[𝓞 E] 𝓞 E') * x z, ?_⟩
    rw [map_mul, map_intCast, hx, ← mul_assoc, ← Int.cast_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_coe.mp hz)]
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨xa, hxa⟩ := ha
    obtain ⟨xb, hxb⟩ := hb
    exact ⟨xa + xb, by rw [map_add, hxa, hxb, mul_add]⟩
  | smul n a _ ha =>
    obtain ⟨xa, hxa⟩ := ha
    refine ⟨(n : 𝓞 E' ⊗[𝓞 E] 𝓞 E') * xa, ?_⟩
    rw [map_mul, map_intCast, hxa, zsmul_eq_mul]
    ring

omit [NumberField E] [NumberField E'] in
/-- Algebra maps out of `A ⊗[R] B` correspond to pairs of algebra maps out of `A` and `B`. -/
theorem bijective_comp_include {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] :
    Function.Bijective fun f : A ⊗[R] B →ₐ[R] C =>
      (f.comp Algebra.TensorProduct.includeLeft, f.comp Algebra.TensorProduct.includeRight) := by
  refine ⟨fun f g h => ?_, fun p => ⟨Algebra.TensorProduct.productMap p.1 p.2, ?_⟩⟩
  · simp only [Prod.mk.injEq] at h
    exact Algebra.TensorProduct.ext h.1 h.2
  · refine Prod.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun b => ?_)
    · simp
    · simp

variable (v : HeightOneSpectrum (𝓞 E))

/-- When `v` does not contain the conductor `d`, the algebra maps from the rings of integers of
the field factors `K_I` to the residue field of `v` correspond to the pairs of algebra maps from
`𝓞 E'` to it, through `φ ↦ (φ ∘ inl, φ ∘ inr)`. -/
theorem bijective_pairHom {d : ℤ} (hd : ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I),
      ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y)
    (hdv : (d : 𝓞 E) ∉ v.asIdeal) :
    Function.Bijective
      fun x : Σ I : FactorIndex E E', 𝓞 (Factor E E' I) →ₐ[𝓞 E] 𝓞 E ⧸ v.asIdeal =>
        (x.2.comp (RingOfIntegers.mapAlgHom (inl x.1)),
          x.2.comp (RingOfIntegers.mapAlgHom (inr x.1))) := by
  classical
  let : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field _
  have h1 := bijective_comp_evalAlgHom (R := 𝓞 E) (κ := 𝓞 E ⧸ v.asIdeal)
    (D := fun I : FactorIndex E E' => 𝓞 (Factor E E' I))
  have h2 := bijective_comp_of_conductor (κ := 𝓞 E ⧸ v.asIdeal) tau tau_injective
    (d : 𝓞 E' ⊗[𝓞 E] 𝓞 E') (fun y => by
      obtain ⟨x, hx⟩ := hd y
      exact ⟨x, by rw [map_intCast, hx]⟩)
    (fun ρ => by
      rw [map_intCast, ← map_intCast (Ideal.Quotient.mk v.asIdeal), Ne,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hdv)
  have h3 := bijective_comp_include (R := 𝓞 E) (A := 𝓞 E') (B := 𝓞 E')
    (C := 𝓞 E ⧸ v.asIdeal)
  convert h3.comp (h2.comp h1) using 1
  funext x
  obtain ⟨I, φ⟩ := x
  refine Prod.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun b => ?_)
  · simp [tau, Algebra.TensorProduct.productMap_apply_tmul]
  · simp [tau, Algebra.TensorProduct.productMap_apply_tmul]

/-- For `v` not containing the conductor `d`, the places of inertia degree one above `v` of the
field factors `K_I` correspond to the pairs of places of inertia degree one of `E'` above `v`:
`u` goes to its restrictions along `inl` and `inr`. -/
def placePairEquiv {d : ℤ} (hd : ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I),
      ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y)
    (hdv : (d : 𝓞 E) ∉ v.asIdeal) :
    (Σ I : FactorIndex E E',
        {u : FinitePlacesAbove (Factor E E' I) v // u.1.asIdeal.inertiaDeg (𝓞 E) = 1}) ≃
      {w : FinitePlacesAbove E' v // w.1.asIdeal.inertiaDeg (𝓞 E) = 1} ×
        {w : FinitePlacesAbove E' v // w.1.asIdeal.inertiaDeg (𝓞 E) = 1} :=
  (Equiv.sigmaCongrRight fun _ => (degreeOneEquiv v).symm).trans
    ((Equiv.ofBijective _ (bijective_pairHom v hd hdv)).trans
      (Equiv.prodCongr (degreeOneEquiv v) (degreeOneEquiv v)))

theorem placePairEquiv_fst_asIdeal {d : ℤ}
    (hd : ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I),
      ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y)
    (hdv : (d : 𝓞 E) ∉ v.asIdeal)
    (x : Σ I : FactorIndex E E',
        {u : FinitePlacesAbove (Factor E E' I) v // u.1.asIdeal.inertiaDeg (𝓞 E) = 1}) :
    (placePairEquiv v hd hdv x).1.1.1.asIdeal =
      Ideal.comap (RingOfIntegers.mapRingHom (inl x.1)) x.2.1.1.asIdeal := by
  obtain ⟨I, u⟩ := x
  ext a
  change a ∈ RingHom.ker (((degreeOneEquiv v).symm u).comp
    (RingOfIntegers.mapAlgHom (inl I))) ↔ _
  rw [Ideal.mem_comap, ← ker_degreeOneEquiv_symm v u, RingHom.mem_ker, RingHom.mem_ker]
  rfl

theorem placePairEquiv_snd_asIdeal {d : ℤ}
    (hd : ∀ y : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I),
      ∃ x : 𝓞 E' ⊗[𝓞 E] 𝓞 E', tau x = (d : ∀ I : FactorIndex E E', 𝓞 (Factor E E' I)) * y)
    (hdv : (d : 𝓞 E) ∉ v.asIdeal)
    (x : Σ I : FactorIndex E E',
        {u : FinitePlacesAbove (Factor E E' I) v // u.1.asIdeal.inertiaDeg (𝓞 E) = 1}) :
    (placePairEquiv v hd hdv x).2.1.1.asIdeal =
      Ideal.comap (RingOfIntegers.mapRingHom (inr x.1)) x.2.1.1.asIdeal := by
  obtain ⟨I, u⟩ := x
  ext a
  change a ∈ RingHom.ker (((degreeOneEquiv v).symm u).comp
    (RingOfIntegers.mapAlgHom (inr I))) ↔ _
  rw [Ideal.mem_comap, ← ker_degreeOneEquiv_symm v u, RingHom.mem_ker, RingHom.mem_ker]
  rfl

end Square

end Langlands.Global.DegreeOnePairs
