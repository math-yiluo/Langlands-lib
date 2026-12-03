import Langlands.Shimura.Unitary.DivisionAllPlacesCyclicAssembly
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Representation.MatrixCoefficient.HilbertComponentProof
import Langlands.Representation.Unitary.AdmissibleFormUniqueness

/-! # Common Hilbert models of local constituents -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.TraceFormula.RestrictedTensor

namespace Langlands.Shimura.HarrisClozel.AllPlaces

/-- A nonzero complex normed space contains a unit vector. -/
theorem exists_unit_vector (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [Nontrivial H] : ∃ a : H, ‖a‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

section Finite

variable {L V : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ L V}

/-- The form induced on an algebraic constituent by a Hilbert occurrence. -/
def occurrenceForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : L →* (E →L[ℂ] E)}
    (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (j : ρ.IntertwiningMap (linearRepresentation τ)) (hj : Function.Injective j) :
    InvariantPositiveForm ρ :=
  (show InvariantPositiveForm (linearRepresentation τ) from ⟨InnerProductSpace.toCore, hτ⟩).comap j hj

/-- The unitary action on the completion for the form of a constituent. -/
def completedAction (b : InvariantPositiveForm ρ) : L →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion) where
  toFun := b.completedLinearMap
  map_one' := ContinuousLinearMap.ext b.completedLinearMap_one
  map_mul' g h := ContinuousLinearMap.ext (b.completedLinearMap_mul g h)

omit [TopologicalSpace L] [IsTopologicalGroup L] in
theorem completedAction_inner (b : InvariantPositiveForm ρ) (g : L) (x y : b.HilbertCompletion) :
    inner ℂ (completedAction b g x) (completedAction b g y) = inner ℂ x y :=
  (b.completedOperator g).inner_map_map x y

/-- Admissibility and algebraic irreducibility give topological irreducibility on completion. -/
theorem completedAction_irreducible (b : InvariantPositiveForm ρ)
    (hcof : ∀ K : OpenSubgroup L, ∃ U : OpenSubgroup L, IsCompact (U : Set L) ∧ U ≤ K)
    (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible) :
    IsTopologicallyIrreducible (completedAction b) :=
  admissibleAlgebraicToClosedIrreducibility L hcof V ρ hρ hI b b.HilbertCompletion
    (completedAction b) b.toHilbert b.denseRange_toHilbert
    (fun g v => (b.completedLinearMap_toHilbert g v).symm) b.inner_toHilbert

omit [TopologicalSpace L] [IsTopologicalGroup L] in
/-- An occurrence preserving the form extends to a nonzero bounded intertwiner. -/
theorem exists_completionIntertwiner (b : InvariantPositiveForm ρ)
    (hI : IsTopologicallyIrreducible (completedAction b))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (τ : L →* (E →L[ℂ] E))
    (j : ρ.IntertwiningMap (linearRepresentation τ))
    (hj : ∀ x y, inner ℂ (j x) (j y) = b.inner x y) :
    ∃ J : boundedIntertwiners (completedAction b) τ, J.val ≠ 0 := by
  have hn (x : V) : ‖j x‖ = ‖b.toHilbert x‖ := by
    have h := (hj x x).trans (b.inner_toHilbert x x).symm
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  let e := j.toLinearMap.extendOfIsometry b.denseRange_toHilbert hn
  have he (v : V) : e (b.toHilbert v) = j v :=
    LinearMap.extendOfIsometry_eq j.toLinearMap b.denseRange_toHilbert hn v
  let J : boundedIntertwiners (completedAction b) τ := ⟨e.toContinuousLinearMap, fun g x => by
    change e (completedAction b g x) = τ g (e x)
    refine b.denseRange_toHilbert.induction_on (p := fun x => e (completedAction b g x) = τ g (e x))
      x (isClosed_eq (e.continuous.comp (completedAction b g).continuous)
        ((τ g).continuous.comp e.continuous)) ?_
    intro v
    change e (b.completedLinearMap g (b.toHilbert v)) = τ g (e (b.toHilbert v))
    rw [b.completedLinearMap_toHilbert, he, he]
    exact Representation.IntertwiningMap.isIntertwining ρ (linearRepresentation τ) j g v⟩
  let : Nontrivial b.HilbertCompletion := hI.1
  obtain ⟨x, hx⟩ := exists_ne (0 : b.HilbertCompletion)
  refine ⟨J, fun h => hx (e.injective ?_)⟩
  simpa only [J, LinearIsometry.coe_toContinuousLinearMap, zero_apply, map_zero] using
    congrArg (fun T : b.HilbertCompletion →L[ℂ] E => T x) h

/-- Two occurrences of the same irreducible admissible representation induce the same
Hilbert model up to rescaling an embedding. -/
theorem exists_formPreservingIntertwiner
    (b : InvariantPositiveForm ρ)
    (hcof : ∀ K : OpenSubgroup L, ∃ U : OpenSubgroup L, IsCompact (U : Set L) ∧ U ≤ K)
    (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : L →* (E →L[ℂ] E)}
    (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (j : ρ.IntertwiningMap (linearRepresentation τ)) (hj : Function.Injective j) :
    ∃ k : ρ.IntertwiningMap (linearRepresentation τ), ∀ v w, inner ℂ (k v) (k w) = b.inner v w := by
  let b' := occurrenceForm hτ j hj
  obtain ⟨a, ha, hab⟩ := b'.exists_pos_rescale_eq b hcof hρ hI
  refine ⟨(Real.sqrt a : ℂ) • j, fun v w => ?_⟩
  rw [hab, InvariantPositiveForm.rescale_inner]
  change inner ℂ ((Real.sqrt a : ℂ) • j v) ((Real.sqrt a : ℂ) • j w) = (a : ℂ) * b'.inner v w
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ha.le]
  rfl

/-- A compact open fixed line of the algebraic constituent gives a reference unit vector
spanning the fixed space in its Hilbert completion. -/
theorem exists_completedReference (b : InvariantPositiveForm ρ)
    (hcof : ∀ K : OpenSubgroup L, ∃ U : OpenSubgroup L, IsCompact (U : Set L) ∧ U ≤ K)
    (hρ : IsAdmissible ρ) (K : OpenSubgroup L)
    (hL : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1) :
    ∃ a : b.HilbertCompletion, ‖a‖ = 1 ∧
      fixedSubspace ((completedAction b).comp K.toSubgroup.subtype) ≤ ℂ ∙ a := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hL
  let x := b.toHilbert v.val
  have hx : x ≠ 0 := by
    intro h
    apply hv
    apply Subtype.ext
    exact (injective_iff_map_eq_zero b.toHilbert).mp b.toHilbert_injective _ h
  let d : ℂ := (‖x‖⁻¹ : ℝ)
  refine ⟨d • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · intro y hy
    have hrec := admissibleSmoothVectorRecovery L hcof V ρ hρ b b.HilbertCompletion
      b.completedRepresentation (fun g => (b.completedOperator g).continuous)
      (Langlands.CoefficientHilbertComponentAux.toHilbertIntertwiner b)
      b.denseRange_toHilbert b.inner_toHilbert
    obtain ⟨z, rfl⟩ := (hrec y).mp ⟨K, fun k => hy k⟩
    change b.toHilbert z ∈ ℂ ∙ (d • x)
    have hz : z ∈ fixedVectors ρ K.toSubgroup := by
      intro k
      apply b.toHilbert_injective
      change b.toHilbert (ρ (k : L) z) = b.toHilbert z
      rw [← b.completedLinearMap_toHilbert]
      exact hy k
    obtain ⟨c, hc⟩ := hspan ⟨z, hz⟩
    have hz' : c • v.val = z := congrArg Subtype.val hc
    have hd : d ≠ 0 := by simp [d, norm_ne_zero_iff.mpr hx]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c * d⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one, ← hz', map_smul]

end Finite

section Infinite

variable {A L : Type} [Group A] [Group L]
  {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  (π : A →* (E →L[ℂ] E)) (π' : A →* (E' →L[ℂ] E')) (incl : L →* A)
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (ρ : Representation ℂ L H)

omit [CompleteSpace H] in
private theorem isometry_norm {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (f : H →ₗ[ℂ] N) (hf : Isometry f) (x : H) :
    ‖f x‖ = ‖x‖ := by
  simpa only [map_zero, dist_zero_right] using hf.dist_eq x 0

private def boundedAction (h : ∀ g x, ‖ρ g x‖ = ‖x‖) : L →* (H →L[ℂ] H) where
  toFun g := (⟨ρ g, h g⟩ : H →ₗᵢ[ℂ] H).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun x => by change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g k := ContinuousLinearMap.ext fun x => by
    change ρ (g * k) x = ρ g (ρ k x)
    rw [map_mul]
    rfl

omit [CompleteSpace H] in
private theorem isTopologicallyIrreducible_boundedAction (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hI : IsClosedIrreducible (⊤ : Subrepresentation ρ)) :
    IsTopologicallyIrreducible (boundedAction ρ hn) := by
  have hnt := Submodule.nontrivial_iff_ne_bot.mpr hI.1
  obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
  refine ⟨⟨x.val, y.val, fun h => hxy (Subtype.ext h)⟩, ?_⟩
  intro Q hQ hInv
  let M : Subrepresentation ρ := ⟨Q, hInv⟩
  exact hI.2.2 M le_top hQ

/-- Two isometric occurrences of one irreducible archimedean constituent give matching
coefficient spaces. -/
theorem exists_infiniteCoefficientSpaces
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hπ' : ∀ g x y, inner ℂ (π' g x) (π' g y) = inner ℂ x y)
    (hπI : IsTopologicallyIrreducible π) (hπ'I : IsTopologicallyIrreducible π')
    (hsplit : ∀ a, ∃ g c, a = incl g * c ∧ ∀ g', incl g' * c = c * incl g')
    (hI : IsClosedIrreducible (⊤ : Subrepresentation ρ))
    (f : ρ.IntertwiningMap (linearRepresentation (π.comp incl))) (hf : Isometry f)
    (f' : ρ.IntertwiningMap (linearRepresentation (π'.comp incl))) (hf' : Isometry f') :
    ∃ c : L → ℂ, Nonempty (CoefficientSpace π incl c × CoefficientSpace π' incl c) := by
  let b := occurrenceForm (fun g => hπ (incl g)) f hf.injective
  have hnorm : ∀ x : H, ‖f x‖ = ‖x‖ := isometry_norm f.toLinearMap hf
  have hnorm' : ∀ x : H, ‖f' x‖ = ‖x‖ := isometry_norm f'.toLinearMap hf'
  have hfeq := Representation.IntertwiningMap.isIntertwining ρ
    (linearRepresentation (π.comp incl)) f
  have hfeq' := Representation.IntertwiningMap.isIntertwining ρ
    (linearRepresentation (π'.comp incl)) f'
  let : InnerProductSpace ℂ H :=
    { ‹NormedSpace ℂ H›, b.toInnerProductCore with
      norm_sq_eq_re_inner := fun x => by
        change ‖x‖ ^ 2 = (inner ℂ (f x) (f x)).re
        rw [← hnorm x]
        exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x) }
  have hn (g : L) (x : H) : ‖ρ g x‖ = ‖x‖ := by
    rw [← hnorm (ρ g x), hfeq g x]
    change ‖π (incl g) (f x)‖ = ‖x‖
    exact ((LinearMap.norm_map_iff_inner_map_map (π (incl g))).mpr (hπ (incl g)) (f x)).trans (hnorm x)
  let σ := boundedAction ρ hn
  have hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y := b.invariant
  have hσI : IsTopologicallyIrreducible σ := isTopologicallyIrreducible_boundedAction ρ hn hI
  let : Nontrivial H := hσI.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨a, ha⟩ := exists_unit_vector H
  let J : boundedIntertwiners σ (π.comp incl) :=
    ⟨(⟨f.toLinearMap, hnorm⟩ : H →ₗᵢ[ℂ] E).toContinuousLinearMap, hfeq⟩
  let J' : boundedIntertwiners σ (π'.comp incl) :=
    ⟨(⟨f'.toLinearMap, hnorm'⟩ : H →ₗᵢ[ℂ] E').toContinuousLinearMap, hfeq'⟩
  have hJ : J.val ≠ 0 := fun h => hx (hf.injective (by
    simpa [J] using congrArg (fun T : H →L[ℂ] E => T x) h))
  have hJ' : J'.val ≠ 0 := fun h => hx (hf'.injective (by
    simpa [J'] using congrArg (fun T : H →L[ℂ] E' => T x) h))
  exact ⟨fun g => inner ℂ a (σ g a), ⟨
    coefficientSpaceOfOccurrence π incl σ hπ hσ hσI a ha
      (span_boundedIntertwiners_eq_top π incl σ hsplit hπI.2 J hJ),
    coefficientSpaceOfOccurrence π' incl σ hπ' hσ hσI a ha
      (span_boundedIntertwiners_eq_top π' incl σ hsplit hπ'I.2 J' hJ')⟩⟩

end Infinite

end Langlands.Shimura.HarrisClozel.AllPlaces
