import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.FiniteCompactAverage
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orbit kernels of invariant forms on admissible blocks

For an admissible block `b` of `GL_n(F)`, `F = ℝ` or `ℂ`, and a `K`-invariant positive form `h`
on its `K`-finite functions, `Block.exists_orbitFunctional_inner` proves that each linear form
`h(u, ·)` is an orbit functional `Λ_θ` (`orbitFunctional`), integrating `K`-finite functions
over finitely many right `K`-orbits against continuous weights: part (i) of
`BlockMatrixCoefficientStatement`. The module also shows that admissibility passes along a group
homomorphism `φ` having a section that is a continuous group homomorphism `ψ` with `φ ∘ ψ = id`
(`Block.isAdmissibleGKModule_comp`). See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.CompactRepresentativeWeights

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

local instance unitaryCompactSpaceBOK {F : Type} [RCLike F] {n : ℕ} :
    CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

namespace Block

variable {F : Type} [RCLike F] {n : ℕ} (b : Block F n)

local notation "Kc" => unitaryCompact F n
local notation "GL" => Langlands.GeneralLinear n F

/-- Right translation by `K = unitaryCompact F n` on the `K`-finite functions of a block. -/
def compactRep : Representation ℂ Kc b.KFinite :=
  b.gkRep.comp (unitaryCompactMatrix F n)

theorem compactRep_apply_coe (k : Kc) (v : b.KFinite) (y : GL) :
    (b.compactRep k v : GL → ℂ) y = (v : GL → ℂ) (y * k) := by
  change (kFiniteRep b.space (fun k _ f hf => b.translate k f hf) (unitaryCompactMatrix F n k) v :
    GL → ℂ) y = _
  rw [kFiniteRep_apply_coe, toUnits_unitaryCompactMatrix]
  rfl

theorem continuous_compactRep (v : b.KFinite) (ℓ : b.KFinite →ₗ[ℂ] ℂ) :
    Continuous fun k : Kc => ℓ (b.compactRep k v) :=
  (kFiniteRep_continuous b.space b.smooth (fun k _ f hf => b.translate k f hf) v ℓ).comp
    (continuous_unitaryCompactMatrix F n)

theorem compactRep_mem_orbitSpan (v : b.KFinite) (k : Kc) :
    b.compactRep k v ∈ FiniteVectors.orbitSpan b.gkRep v :=
  FiniteVectors.action_mem_orbitSpan b.gkRep (unitaryCompactMatrix F n k) v

instance finiteDimensional_orbitSpan (v : b.KFinite) :
    FiniteDimensional ℂ (FiniteVectors.orbitSpan b.gkRep v) :=
  kFiniteRep_isFiniteVector b.space (fun k _ f hf => b.translate k f hf) v

instance free_orbitSpan (v : b.KFinite) : Module.Free ℂ (FiniteVectors.orbitSpan b.gkRep v) :=
  @Module.Free.of_divisionRing ℂ (FiniteVectors.orbitSpan b.gkRep v) _ (Submodule.addCommGroup _) _

theorem isFiniteVector_compactRep (v : b.KFinite) :
    FiniteVectors.IsFiniteVector b.compactRep v := by
  have hfg : (FiniteVectors.orbitSpan b.gkRep v).FG :=
    Module.Finite.iff_fg.mp (b.finiteDimensional_orbitSpan v)
  refine Module.Finite.iff_fg.mpr (hfg.of_le (Submodule.span_le.mpr ?_))
  rintro _ ⟨k, rfl⟩
  exact b.compactRep_mem_orbitSpan v k

/-! ### Admissibility of the action of `K` -/

/-- A unitary matrix as an element of the subgroup `K` of `GL_n(F)`: the inverse of
`unitaryCompactMatrix`. -/
def unitaryMatrixCompact : Matrix.unitaryGroup (Fin n) F →* unitaryCompact F n :=
  (Unitary.toUnits).codRestrict (unitaryCompact F n) fun k => k.prop

omit b in
theorem continuous_unitaryMatrixCompact :
    Continuous (unitaryMatrixCompact (F := F) (n := n)) :=
  (Units.continuous_iff.mpr ⟨continuous_subtype_val,
    continuous_star.comp continuous_subtype_val⟩).subtype_mk _

omit b in
theorem unitaryCompactMatrix_unitaryMatrixCompact (g : Matrix.unitaryGroup (Fin n) F) :
    unitaryCompactMatrix F n (unitaryMatrixCompact g) = g :=
  Subtype.ext rfl

omit b in
/-- Admissibility is inherited along a group homomorphism `φ` with a section `ψ` that is a
continuous group homomorphism, `φ ∘ ψ = id`. -/
theorem isAdmissibleGKModule_comp {K K' V : Type*} [Group K] [Group K'] [TopologicalSpace K]
    [TopologicalSpace K'] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (φ : K' →* K) (ψ : K →* K') (hψ : Continuous ψ) (hφψ : ∀ g, φ (ψ g) = g)
    (hρ : IsAdmissibleGKModule ρ) : IsAdmissibleGKModule (ρ.comp φ) := by
  intro d τ hτ
  have hle : gkIntertwiners (ρ.comp φ) d τ ≤ gkIntertwiners ρ d (τ.comp ψ) := by
    intro T hT g x
    rw [MonoidHom.comp_apply, hT (ψ g) x, MonoidHom.comp_apply, hφψ]
  have := hρ d (τ.comp ψ) (hτ.comp hψ)
  exact Submodule.finiteDimensional_of_le hle

theorem isAdmissibleGKModule_compactRep (hb : IsAdmissibleGKModule b.gkRep) :
    IsAdmissibleGKModule b.compactRep :=
  isAdmissibleGKModule_comp b.gkRep (unitaryCompactMatrix F n) unitaryMatrixCompact
    continuous_unitaryMatrixCompact unitaryCompactMatrix_unitaryMatrixCompact hb

/-! ### Coefficients -/

/-- The coefficient map `w ↦ (k ↦ ℓ(R(k⁻¹) w))`, an intertwiner from the action of `K` to the
left regular representation on `C(K, ℂ)`. -/
def coefficient (ℓ : Module.Dual ℂ b.KFinite) :
    b.compactRep.IntertwiningMap (leftRegular (K := unitaryCompact F n)) where
  toLinearMap :=
    { toFun := fun w => ⟨fun k => ℓ (b.compactRep k⁻¹ w),
        (b.continuous_compactRep w ℓ).comp continuous_inv⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  isIntertwining' g := by
    ext w k
    simp [leftRegular_apply, mul_inv_rev, map_mul, Module.End.mul_apply]

theorem coefficient_apply (ℓ : Module.Dual ℂ b.KFinite) (w : b.KFinite) (k : Kc) :
    b.coefficient ℓ w k = ℓ (b.compactRep k⁻¹ w) :=
  rfl

/-- The coefficient `k ↦ α(R(k⁻¹) u)` of a linear functional `α` on the orbit span of `u`. -/
def orbitCoefficient (u : b.KFinite) :
    Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u) →ₗ[ℂ] C(Kc, ℂ) where
  toFun α := ⟨fun k => α ⟨b.compactRep k⁻¹ u, b.compactRep_mem_orbitSpan u k⁻¹⟩, by
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend α
    have e : (fun k : Kc => α ⟨b.compactRep k⁻¹ u, b.compactRep_mem_orbitSpan u k⁻¹⟩) =
        fun k => ℓ (b.compactRep k⁻¹ u) := by
      funext k
      rw [← hℓ]
      rfl
    rw [e]
    exact (b.continuous_compactRep u ℓ).comp continuous_inv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orbitCoefficient_apply (u : b.KFinite)
    (α : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u)) (k : Kc) :
    b.orbitCoefficient u α k = α ⟨b.compactRep k⁻¹ u, b.compactRep_mem_orbitSpan u k⁻¹⟩ :=
  rfl

theorem isFiniteVector_orbitCoefficient (u : b.KFinite)
    (α : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u)) :
    FiniteVectors.IsFiniteVector leftRegular (b.orbitCoefficient u α) := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend α
  have e : b.orbitCoefficient u α = b.coefficient ℓ u := by
    ext k
    rw [orbitCoefficient_apply, coefficient_apply, ← hℓ]
    rfl
  rw [e]
  exact FiniteVectors.IsFiniteVector.map _ (b.isFiniteVector_compactRep u)

/-! ### Invariant forms -/

/-- The linear functional `w ↦ h(v, w)` of a positive form `h`. -/
def innerRight (h : InvariantPositiveForm b.gkRep) (v : b.KFinite) : Module.Dual ℂ b.KFinite where
  toFun w := h.inner v w
  map_add' w₁ w₂ := by
    rw [← h.conj_inner_symm, h.add_left, map_add, h.conj_inner_symm, h.conj_inner_symm]
  map_smul' a w := by
    rw [← h.conj_inner_symm, h.smul_left, map_mul, h.conj_inner_symm, RingHom.id_apply,
      RCLike.conj_conj, smul_eq_mul]

theorem innerRight_apply (h : InvariantPositiveForm b.gkRep) (v w : b.KFinite) :
    b.innerRight h v w = h.inner v w :=
  rfl

theorem inner_compactRep_inv (h : InvariantPositiveForm b.gkRep) (k : Kc) (a c : b.KFinite) :
    h.inner (b.compactRep k⁻¹ a) c = h.inner a (b.compactRep k c) := by
  have e := h.invariant (unitaryCompactMatrix F n k) (b.compactRep k⁻¹ a) c
  change h.inner (b.compactRep k (b.compactRep k⁻¹ a)) (b.compactRep k c) = _ at e
  rw [← e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem continuous_apply_mul (v : b.KFinite) (y : GL) :
    Continuous fun k : Kc => (v : GL → ℂ) (y * k) := by
  have e := b.continuous_compactRep v (kFiniteEval b.space y)
  simpa only [kFiniteEval_apply, compactRep_apply_coe] using e

/-! ### Haar measure -/

section Haar

variable [MeasurableSpace (unitaryCompact F n)] [BorelSpace (unitaryCompact F n)]
  (μK : Measure (unitaryCompact F n)) [μK.IsHaarMeasure]

omit b in
theorem integrable_of_continuous {f : Kc → ℂ} (hf : Continuous f) : Integrable f μK :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Gram pairing `(β, α) ↦ ∫ conj(c_β(k)) c_α(k) dk` of the coefficients of functionals on
the orbit span of `u`, conjugate-linear in `β`. -/
def gram (u : b.KFinite) :
    Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u) →ₗ⋆[ℂ]
      Module.Dual ℂ (Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u)) where
  toFun β :=
    { toFun := fun α => ∫ k, conj (b.orbitCoefficient u β k) * b.orbitCoefficient u α k ∂μK
      map_add' := fun α₁ α₂ => by
        simp only [map_add, ContinuousMap.add_apply, mul_add]
        exact integral_add
          (integrable_of_continuous μK ((Complex.continuous_conj.comp (map_continuous _)).mul
            (map_continuous _)))
          (integrable_of_continuous μK ((Complex.continuous_conj.comp (map_continuous _)).mul
            (map_continuous _)))
      map_smul' := fun a α => by
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext k
        ring }
  map_add' β₁ β₂ := by
    ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      ContinuousMap.add_apply, add_mul]
    exact integral_add
      (integrable_of_continuous μK ((Complex.continuous_conj.comp (map_continuous _)).mul
        (map_continuous _)))
      (integrable_of_continuous μK ((Complex.continuous_conj.comp (map_continuous _)).mul
        (map_continuous _)))
  map_smul' a β := by
    ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      ContinuousMap.smul_apply, smul_eq_mul, map_mul]
    rw [← integral_const_mul]
    congr 1
    funext k
    ring

theorem gram_apply (u : b.KFinite) (β α : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u)) :
    b.gram μK u β α =
      ∫ k, conj (b.orbitCoefficient u β k) * b.orbitCoefficient u α k ∂μK :=
  rfl

/-- A weight representing evaluation at `u` against the coefficients of the orbit span of `u`. -/
theorem exists_orbitCoefficient_repr (u : b.KFinite) :
    ∃ γ : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u),
      ∀ α : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u),
        α ⟨u, FiniteVectors.self_mem_orbitSpan b.gkRep u⟩ =
          ∫ k, conj (b.orbitCoefficient u γ k) * b.orbitCoefficient u α k ∂μK := by
  let evu := Module.Dual.eval ℂ (FiniteVectors.orbitSpan b.gkRep u)
    ⟨u, FiniteVectors.self_mem_orbitSpan b.gkRep u⟩
  suffices hmem : evu ∈ LinearMap.range (b.gram μK u) by
    obtain ⟨γ, hγ⟩ := hmem
    refine ⟨γ, fun α => ?_⟩
    rw [← gram_apply, hγ]
    rfl
  by_contra hnot
  obtain ⟨Φ, hΦ, hle⟩ := Submodule.exists_le_ker_of_notMem hnot
  set f := (Module.evalEquiv ℂ (Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u))).symm Φ
  have hf : ∀ ξ, ξ f = Φ ξ := fun ξ => Module.apply_evalEquiv_symm_apply _ _ ξ Φ
  have hfu : b.orbitCoefficient u f 1 ≠ 0 := by
    rw [← hf] at hΦ
    convert hΦ using 2
    simp [orbitCoefficient_apply, evu]
  have h0 : b.gram μK u f f = 0 := by
    rw [hf]
    exact hle (LinearMap.mem_range_self _ f)
  rw [gram_apply] at h0
  have hreal : (fun k => conj (b.orbitCoefficient u f k) * b.orbitCoefficient u f k) =
      fun k => ((‖b.orbitCoefficient u f k‖ ^ 2 : ℝ) : ℂ) := by
    funext k
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hreal, integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
  have hpos : 0 < ∫ k, ‖b.orbitCoefficient u f k‖ ^ 2 ∂μK :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((map_continuous _).norm.pow 2) (HasCompactSupport.of_compactSpace _)
      (fun k => by positivity) (x := 1) (by positivity)
  exact hpos.ne' h0

omit [BorelSpace (unitaryCompact F n)] [μK.IsHaarMeasure] in
/-- `h(u, v) = ∫ c(k) h(u, R(k) v) dk` for the weight `c` representing evaluation at `u`. -/
theorem inner_eq_integral (h : InvariantPositiveForm b.gkRep) (u : b.KFinite)
    (γ : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u))
    (hγ : ∀ α : Module.Dual ℂ (FiniteVectors.orbitSpan b.gkRep u),
        α ⟨u, FiniteVectors.self_mem_orbitSpan b.gkRep u⟩ =
          ∫ k, conj (b.orbitCoefficient u γ k) * b.orbitCoefficient u α k ∂μK)
    (v : b.KFinite) :
    h.inner u v = ∫ k, b.orbitCoefficient u γ k * h.inner u (b.compactRep k v) ∂μK := by
  have e := hγ ((b.innerRight h v).comp (FiniteVectors.orbitSpan b.gkRep u).subtype)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, innerRight_apply,
    orbitCoefficient_apply] at e
  rw [← h.conj_inner_symm, e, ← integral_conj]
  congr 1
  funext k
  rw [map_mul, RCLike.conj_conj, h.conj_inner_symm, inner_compactRep_inv]
  rfl

omit b [BorelSpace (unitaryCompact F n)] [μK.IsHaarMeasure] in
theorem orbitFunctional_single (y : GL) (ξ : C(Kc, ℂ)) (φ : GL → ℂ) :
    orbitFunctional μK (Finsupp.single y ξ) φ = ∫ k, ξ k * φ (y * k) ∂μK := by
  unfold orbitFunctional
  rw [Finsupp.sum_single_index]
  simp

theorem orbitFunctional_finset_sum {ι : Type*} (s : Finset ι) (θ : ι → GL →₀ C(Kc, ℂ))
    (v : b.KFinite) :
    orbitFunctional μK (∑ i ∈ s, θ i) (v : GL → ℂ) =
      ∑ i ∈ s, orbitFunctional μK (θ i) (v : GL → ℂ) := by
  unfold orbitFunctional
  rw [Finsupp.sum_finsetSum_index]
  · intro y
    simp
  · intro y ξ₁ ξ₂
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add
      (integrable_of_continuous μK ((map_continuous _).mul (b.continuous_apply_mul v y)))
      (integrable_of_continuous μK ((map_continuous _).mul (b.continuous_apply_mul v y)))

/-- Part (i) of the block matrix-coefficient statement: `h(u, ·)` is an orbit functional on the
`K`-finite functions. -/
theorem exists_orbitFunctional_inner (hb : IsAdmissibleGKModule b.gkRep)
    (h : InvariantPositiveForm b.gkRep) (u : b.KFinite) :
    ∃ θ : GL →₀ C(Kc, ℂ), ∀ v : b.KFinite,
      h.inner u v = orbitFunctional μK θ (v : GL → ℂ) := by
  obtain ⟨γ, hγ⟩ := b.exists_orbitCoefficient_repr μK u
  have hfin : ∀ v, FiniteVectors.IsFiniteVector b.compactRep v := b.isFiniteVector_compactRep
  have hc : ∀ (v : b.KFinite) (ℓ : Module.Dual ℂ b.KFinite),
      Continuous fun k => ℓ (b.compactRep k v) := fun v ℓ => b.continuous_compactRep v ℓ
  obtain ⟨E, hE, hmem⟩ := exists_finiteDimensional_algebraicCompactAverage b.compactRep hfin hc
    μK (b.isAdmissibleGKModule_compactRep hb) (b.orbitCoefficient u γ)
    (b.isFiniteVector_orbitCoefficient u γ)
  obtain ⟨m, p, a, hsum⟩ := exists_sum_of_separating (kFiniteEval b.space) E
    (fun s _ hs => eq_zero_of_kFiniteEval b.space s hs) (b.innerRight h u)
  refine ⟨∑ i, Finsupp.single (p i) (a i • b.orbitCoefficient u γ), fun v => ?_⟩
  have h1 : h.inner u v = b.innerRight h u
      (algebraicCompactAverage b.compactRep hfin hc μK (b.orbitCoefficient u γ) v) := by
    rw [dual_algebraicCompactAverage]
    exact b.inner_eq_integral μK h u γ hγ v
  rw [h1, hsum _ (hmem v), orbitFunctional_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dual_algebraicCompactAverage, orbitFunctional_single, ← integral_const_mul]
  congr 1
  funext k
  rw [kFiniteEval_apply, compactRep_apply_coe, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]

end Haar

end Block

end Langlands.NormalizedIntertwining.Archimedean
