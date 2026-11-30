import Langlands.Representation.Plancherel.DiscreteSeriesOrbitMeasure
import Langlands.Representation.Plancherel.FormalDegreeComparisons
import Langlands.Representation.Category.Contragredient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.Representation.Unitary.ConjugateSpace

/-! # Contragredient, conjugation and translation on discrete-series twist orbits -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal ComplexConjugate

namespace Langlands.Plancherel

universe uG uV uI

/-! ### The smooth contragredient on classes -/

section Classes

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The smooth contragredient of a twist is the inverse twist of the smooth contragredient,
on the smooth dual. -/
theorem SmoothDualClass.contragredient_twist (hG : CompactOpenCofinal G) (χ : G →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set G)) (a : SmoothDualClass.{0, uG, uV} (k := ℂ) (G := G)) :
    SmoothDualClass.contragredient hG (SmoothDualClass.twist χ hχ a) =
      SmoothDualClass.twist χ⁻¹ (isOpen_ker_inv hχ) (SmoothDualClass.contragredient hG a) := by
  induction a using Quotient.inductionOn with
  | h A => exact Quotient.sound ⟨IrreducibleAdmissibleRep.contragredientTwistIso hG χ hχ A⟩

omit [IsTopologicalGroup G] in
/-- Twisting depends only on the character. -/
theorem SmoothDualClass.twist_congr {χ η : G →* ℂˣ} (h : χ = η)
    (hχ : IsOpen (χ.ker : Set G)) (hη : IsOpen (η.ker : Set G))
    (a : SmoothDualClass.{0, uG, uV} (k := ℂ) (G := G)) :
    SmoothDualClass.twist χ hχ a = SmoothDualClass.twist η hη a := by
  subst h
  rfl

variable (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G)
  [MeasurableSpace (G ⧸ A)] [BorelSpace (G ⧸ A)]
  (μ : Measure (G ⧸ A)) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (hcof : CompactOpenCofinal G)

include hcof in
/-- The smooth contragredient of a discrete-series class is a discrete-series class for the
same inversion-invariant quotient Haar measure. -/
theorem isDiscreteSeriesClass_contragredient
    (ω : SmoothDualClass.{0, uG, uV} (k := ℂ) (G := G))
    (hω : IsDiscreteSeriesClass A hA μ ω) :
    IsDiscreteSeriesClass A hA μ (SmoothDualClass.contragredient hcof ω) := by
  induction ω using Quotient.inductionOn with
  | h π =>
    exact HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
      A hA μ hcof hω

/-- The smooth contragredient on discrete-series classes. -/
def DiscreteSeriesClass.contragredient (ω : DiscreteSeriesClass.{uG, uV} A hA μ) :
    DiscreteSeriesClass.{uG, uV} A hA μ :=
  ⟨SmoothDualClass.contragredient hcof ω.val,
    isDiscreteSeriesClass_contragredient A hA μ hcof ω.val ω.property⟩

@[simp]
theorem DiscreteSeriesClass.contragredient_val (ω : DiscreteSeriesClass.{uG, uV} A hA μ) :
    (DiscreteSeriesClass.contragredient A hA μ hcof ω).val =
      SmoothDualClass.contragredient hcof ω.val :=
  rfl

/-- The contragredient of the class of `π` is the class of the smooth contragredient of `π`. -/
theorem DiscreteSeriesClass.contragredient_discreteSeriesClass
    (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := G))
    (hπ : IsSquareIntegrableModCentralSubgroup A hA π.obj.representation μ) :
    DiscreteSeriesClass.contragredient A hA μ hcof (discreteSeriesClass A hA μ π hπ) =
      discreteSeriesClass A hA μ (IrreducibleAdmissibleRep.contragredient hcof π)
        (HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
          A hA μ hcof hπ) :=
  rfl

/-- The contragredient is an involution of the discrete-series classes. -/
theorem DiscreteSeriesClass.contragredient_contragredient
    (ω : DiscreteSeriesClass.{uG, uV} A hA μ) :
    DiscreteSeriesClass.contragredient A hA μ hcof
        (DiscreteSeriesClass.contragredient A hA μ hcof ω) = ω :=
  Subtype.ext (SmoothDualClass.contragredient_contragredient hcof ω.val)

/-- The contragredient as a permutation of the discrete-series classes. -/
def DiscreteSeriesClass.contragredientEquiv :
    DiscreteSeriesClass.{uG, uV} A hA μ ≃ DiscreteSeriesClass.{uG, uV} A hA μ :=
  Function.Involutive.toPerm _ (DiscreteSeriesClass.contragredient_contragredient A hA μ hcof)

@[simp]
theorem DiscreteSeriesClass.contragredientEquiv_apply
    (ω : DiscreteSeriesClass.{uG, uV} A hA μ) :
    DiscreteSeriesClass.contragredientEquiv A hA μ hcof ω =
      DiscreteSeriesClass.contragredient A hA μ hcof ω :=
  rfl

@[simp]
theorem DiscreteSeriesClass.contragredientEquiv_symm :
    (DiscreteSeriesClass.contragredientEquiv A hA μ hcof).symm =
      DiscreteSeriesClass.contragredientEquiv A hA μ hcof :=
  rfl

end Classes

section ClassesTwist

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G)
  [MeasurableSpace (G ⧸ A)] [BorelSpace (G ⧸ A)]
  (μ : Measure (G ⧸ A)) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (hcof : CompactOpenCofinal G) {I : Type uI} (ν : I → (G →* ℝ≥0ˣ))

/-- The contragredient of a unitary unramified twist is the inverse twist of the
contragredient. -/
theorem DiscreteSeriesClass.contragredient_smul (z : unitaryUnramifiedCharacters ν)
    (ω : DiscreteSeriesClass.{uG, uV} A hA μ) :
    DiscreteSeriesClass.contragredient A hA μ hcof (z • ω) =
      z⁻¹ • DiscreteSeriesClass.contragredient A hA μ hcof ω := by
  apply Subtype.ext
  rw [DiscreteSeriesClass.contragredient_val, unitaryUnramified_smul_val,
    unitaryUnramified_smul_val, DiscreteSeriesClass.contragredient_val,
    SmoothDualClass.contragredient_twist]
  exact SmoothDualClass.twist_congr rfl _ _ _

end ClassesTwist

/-! ### Transport of orbits -/

section Orbits

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G)
  [MeasurableSpace (G ⧸ A)] (μ : Measure (G ⧸ A)) [μ.IsHaarMeasure]
  {I : Type uI} (ν : I → (G →* ℝ≥0ˣ))

set_option hygiene false in
local notation "X" => unitaryUnramifiedCharacters ν
set_option hygiene false in
local notation "DS" => DiscreteSeriesClass.{uG, uV} A hA μ
set_option hygiene false in
local notation "Orb" => discreteSeriesOrbit A hA μ ν

variable {ν}
variable (Φ : DS → DS) (σ : X →* X) (hΦ : ∀ (z : X) (x : DS), Φ (z • x) = σ z • Φ x)

include hΦ in
/-- An equivariant map carries stabilizers into stabilizers via `σ`. -/
theorem map_discreteSeriesStabilizer_le (ω : DS) :
    (discreteSeriesStabilizer A hA μ ν ω).map σ ≤ discreteSeriesStabilizer A hA μ ν (Φ ω) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z • ω = ω := hz
  change σ z • Φ ω = Φ ω
  rw [← hΦ, hz']

include hΦ in
/-- An equivariant map sends an orbit into the orbit of any class in the orbit of its image. -/
def discreteSeriesOrbitTransport (ω ω' : DS) (hω : Φ ω ∈ Orb ω') : Orb ω → Orb ω' :=
  fun x => ⟨Φ x.val, by
    obtain ⟨z, hz⟩ := x.property
    obtain ⟨s, hs⟩ := hω
    change z • ω = x.val at hz
    change s • ω' = Φ ω at hs
    refine ⟨σ z * s, ?_⟩
    change (σ z * s) • ω' = Φ x.val
    rw [mul_smul, hs, ← hΦ, hz]⟩

@[simp]
theorem discreteSeriesOrbitTransport_val (ω ω' : DS) (hω : Φ ω ∈ Orb ω') (x : Orb ω) :
    (discreteSeriesOrbitTransport A hA μ Φ σ hΦ ω ω' hω x).val = Φ x.val :=
  rfl

/-- In terms of the twisting maps, the transport is `z ↦ σ(z) s` for any `s` with
`s ω' = Φ ω`. -/
theorem discreteSeriesOrbitTransport_orbitMap (ω ω' : DS) (hω : Φ ω ∈ Orb ω') (s : X)
    (hs : s • ω' = Φ ω) (z : X) :
    discreteSeriesOrbitTransport A hA μ Φ σ hΦ ω ω' hω (discreteSeriesOrbitMap A hA μ ν ω z) =
      discreteSeriesOrbitMap A hA μ ν ω' (σ z * s) := by
  apply Subtype.ext
  rw [discreteSeriesOrbitTransport_val, discreteSeriesOrbitMap_val, discreteSeriesOrbitMap_val,
    hΦ, mul_smul, hs]

theorem discreteSeriesOrbitTransport_comp_orbitMap (ω ω' : DS) (hω : Φ ω ∈ Orb ω') (s : X)
    (hs : s • ω' = Φ ω) :
    discreteSeriesOrbitTransport A hA μ Φ σ hΦ ω ω' hω ∘ discreteSeriesOrbitMap A hA μ ν ω =
      discreteSeriesOrbitMap A hA μ ν ω' ∘ fun z => σ z * s :=
  funext fun z => discreteSeriesOrbitTransport_orbitMap A hA μ Φ σ hΦ ω ω' hω s hs z

theorem continuous_discreteSeriesOrbitTransport (hσ : Continuous σ) (ω ω' : DS)
    (hω : Φ ω ∈ Orb ω') :
    Continuous (discreteSeriesOrbitTransport A hA μ Φ σ hΦ ω ω' hω) := by
  obtain ⟨s, hs⟩ := hω
  rw [(isOpenQuotientMap_discreteSeriesOrbitMap A hA μ ν ω).isQuotientMap.continuous_iff,
    discreteSeriesOrbitTransport_comp_orbitMap A hA μ Φ σ hΦ ω ω' ⟨s, hs⟩ s hs]
  exact (continuous_discreteSeriesOrbitMap A hA μ ν ω').comp (hσ.mul continuous_const)

/-- An equivariant permutation of the discrete-series classes, over a continuous automorphism
of the character group with continuous inverse, gives homeomorphisms between orbits. -/
def discreteSeriesOrbitHomeomorph' (Ψ : DS ≃ DS) (τ : X ≃* X) (hτ : Continuous τ)
    (hτ' : Continuous τ.symm) (hΨ : ∀ (z : X) (x : DS), Ψ (z • x) = τ z • Ψ x)
    (ω ω' : DS) (hω : Ψ ω ∈ Orb ω') : Orb ω ≃ₜ Orb ω' where
  toFun := discreteSeriesOrbitTransport A hA μ Ψ τ.toMonoidHom hΨ ω ω' hω
  invFun := discreteSeriesOrbitTransport A hA μ Ψ.symm τ.symm.toMonoidHom
    (fun z x => by
      apply Ψ.injective
      rw [Ψ.apply_symm_apply, hΨ, Ψ.apply_symm_apply]
      change z • x = τ (τ.symm z) • x
      rw [τ.apply_symm_apply])
    ω' ω (by
      obtain ⟨s, hs⟩ := hω
      change s • ω' = Ψ ω at hs
      refine ⟨τ.symm s⁻¹, ?_⟩
      change τ.symm s⁻¹ • ω = Ψ.symm ω'
      apply Ψ.injective
      rw [Ψ.apply_symm_apply, hΨ, τ.apply_symm_apply, ← hs, inv_smul_smul])
  left_inv x := Subtype.ext (Ψ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (Ψ.apply_symm_apply x.val)
  continuous_toFun :=
    continuous_discreteSeriesOrbitTransport A hA μ Ψ τ.toMonoidHom hΨ hτ ω ω' hω
  continuous_invFun :=
    continuous_discreteSeriesOrbitTransport A hA μ _ τ.symm.toMonoidHom _ hτ' ω' _ _

@[simp]
theorem discreteSeriesOrbitHomeomorph'_val (Ψ : DS ≃ DS) (τ : X ≃* X) (hτ : Continuous τ)
    (hτ' : Continuous τ.symm) (hΨ : ∀ (z : X) (x : DS), Ψ (z • x) = τ z • Ψ x)
    (ω ω' : DS) (hω : Ψ ω ∈ Orb ω') (x : Orb ω) :
    (discreteSeriesOrbitHomeomorph' A hA μ Ψ τ hτ hτ' hΨ ω ω' hω x).val = Ψ x.val :=
  rfl

/-- Self-twist groups correspond under an equivariant permutation. -/
theorem discreteSeriesStabilizer_map_equiv (Ψ : DS ≃ DS) (τ : X ≃* X)
    (hΨ : ∀ (z : X) (x : DS), Ψ (z • x) = τ z • Ψ x) (ω : DS) :
    (discreteSeriesStabilizer A hA μ ν ω).map τ.toMonoidHom =
      discreteSeriesStabilizer A hA μ ν (Ψ ω) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w • ω = ω := hw
    change τ w • Ψ ω = Ψ ω
    rw [← hΨ, hw']
  · intro hz
    refine ⟨τ.symm z, ?_, τ.apply_symm_apply z⟩
    change τ.symm z • ω = ω
    apply Ψ.injective
    rw [hΨ, τ.apply_symm_apply]
    exact hz

/-- The stabilizers of `ω` and of any class in the orbit of its image have the same
cardinality. -/
theorem nat_card_discreteSeriesStabilizer_eq (Ψ : DS ≃ DS) (τ : X ≃* X)
    (hΨ : ∀ (z : X) (x : DS), Ψ (z • x) = τ z • Ψ x) (ω ω' : DS) (hω : Ψ ω ∈ Orb ω') :
    Nat.card (discreteSeriesStabilizer A hA μ ν ω) =
      Nat.card (discreteSeriesStabilizer A hA μ ν ω') := by
  obtain ⟨s, hs⟩ := hω
  have h1 : discreteSeriesStabilizer A hA μ ν ω' = discreteSeriesStabilizer A hA μ ν (Ψ ω) := by
    rw [← hs, discreteSeriesStabilizer_unitaryTwist]
  rw [h1, ← discreteSeriesStabilizer_map_equiv A hA μ Ψ τ hΨ ω]
  exact Nat.card_congr ((discreteSeriesStabilizer A hA μ ν ω).equivMapOfInjective
    τ.toMonoidHom τ.injective).toEquiv

/-- The transport of orbits preserves the orbit measures built from a character measure
invariant under `z ↦ σ(z) s`. -/
theorem measurePreserving_discreteSeriesOrbitTransport (hσ : Continuous σ) (ω ω' : DS)
    (hω : Φ ω ∈ Orb ω') [Finite (discreteSeriesStabilizer A hA μ ν ω)]
    [Finite (discreteSeriesStabilizer A hA μ ν ω')]
    (hcard : Nat.card (discreteSeriesStabilizer A hA μ ν ω) =
      Nat.card (discreteSeriesStabilizer A hA μ ν ω'))
    (lam : Measure X) (s : X) (hs : s • ω' = Φ ω)
    (hlam : Measure.map (fun z => σ z * s) lam = lam) :
    MeasurePreserving (discreteSeriesOrbitTransport A hA μ Φ σ hΦ ω ω' hω)
      (discreteSeriesOrbitMeasure ν A hA μ ω lam) (discreteSeriesOrbitMeasure ν A hA μ ω' lam) := by
  have hc := continuous_discreteSeriesOrbitTransport A hA μ Φ σ hΦ hσ ω ω' hω
  have hm : Measurable (fun z : X => σ z * s) := (hσ.mul continuous_const).measurable
  refine ⟨hc.measurable, ?_⟩
  unfold discreteSeriesOrbitMeasure
  rw [Measure.map_smul, Measure.map_map hc.measurable
      (continuous_discreteSeriesOrbitMap A hA μ ν ω).measurable,
    discreteSeriesOrbitTransport_comp_orbitMap A hA μ Φ σ hΦ ω ω' hω s hs,
    ← Measure.map_map (continuous_discreteSeriesOrbitMap A hA μ ν ω').measurable hm,
    hlam, hcard]
  exact hc.measurable.aemeasurable

end Orbits

/-! ### Formal degree of the contragredient and the conjugate of a unitary representation -/

section Degree

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G)
  [MeasurableSpace (G ⧸ A)] [BorelSpace (G ⧸ A)]
  (μ : Measure (G ⧸ A)) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (hcof : CompactOpenCofinal G)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- The smooth contragredient of a square-integrable irreducible representation has the same
formal degree. -/
theorem representationFormalDegree_smoothContragredient
    (hsq : IsSquareIntegrableModCentralSubgroup A hA ρ μ) (hi : ρ.IsIrreducible)
    (hsq' : IsSquareIntegrableModCentralSubgroup A hA (smoothContragredient ρ) μ)
    (hi' : (smoothContragredient ρ).IsIrreducible) :
    representationFormalDegree A hA μ hcof hsq' hi' =
      representationFormalDegree A hA μ hcof hsq hi := by
  let cρ := Classical.choose hsq.2
  let cσ := Classical.choose hsq'.2
  let hρ : ∀ (a : A) (v : V), ρ a v =
      ((cρ.character.comp (Subgroup.inclusion hA)) a : ℂ) • v :=
    fun a v => cρ.acts (Subgroup.inclusion hA a) v
  let hσ : ∀ (a : A) (w : SmoothDual ρ), smoothContragredient ρ a w =
      ((cσ.character.comp (Subgroup.inclusion hA)) a : ℂ) • w :=
    fun a w => cσ.acts (Subgroup.inclusion hA a) w
  apply HarishChandraSchwartz.formalDegree_unique A hA μ hσ hcof hsq' hi'
    (orthogonalityIntegral_eq_representationFormalDegree A hA μ hcof hσ hsq' hi')
  intro m₁ ℓ₁ m₂ ℓ₂
  obtain ⟨x₁, rfl⟩ := smoothBidual_surjective_of_compact_cofinal hcof ρ hsq.1 ℓ₁
  obtain ⟨x₂, rfl⟩ := smoothBidual_surjective_of_compact_cofinal hcof ρ hsq.1 ℓ₂
  have h := orthogonalityIntegral_eq_representationFormalDegree A hA μ hcof hρ hsq hi
    x₂ m₂ x₁ m₁
  have hswap : HarishChandraSchwartz.orthogonalityIntegral A μ hσ hσ m₁
      (smoothBidual hsq.1.1 x₁) m₂ (smoothBidual hsq.1.1 x₂) =
      HarishChandraSchwartz.orthogonalityIntegral A μ hρ hρ x₂ m₂ x₁ m₁ := by
    unfold HarishChandraSchwartz.orthogonalityIntegral
    congr 1
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [HarishChandraSchwartz.orthogonalityIntegrand_mk,
      HarishChandraSchwartz.orthogonalityIntegrand_mk]
    change m₁.val (ρ g⁻¹ x₁) * m₂.val (ρ g⁻¹⁻¹ x₂) = m₂.val (ρ g x₂) * m₁.val (ρ g⁻¹ x₁)
    rw [inv_inv, mul_comm]
  rw [hswap, h]
  change _ = _ * m₁.val x₂ * m₂.val x₁
  ring

variable (b : InvariantPositiveForm ρ) (hρ : IsAdmissible ρ)

/-- The conjugate of an admissible representation with an invariant positive definite
Hermitian form is equivalent to its smooth contragredient, by `v ↦ b(v, -)`. -/
def conjEquivSmoothContragredient :
    (ConjSpace.rep ρ).Equiv (smoothContragredient ρ) :=
  Representation.Equiv.mk
    { toFun := fun v => b.smoothDualEquiv hcof hρ ((ConjSpace.equiv V).symm v)
      invFun := fun ℓ => ConjSpace.equiv V ((b.smoothDualEquiv hcof hρ).symm ℓ)
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun c v => by
        rw [ConjSpace.smul_def, LinearEquiv.symm_apply_apply, map_smulₛₗ]
        simp
      left_inv := fun v => by
        simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      right_inv := fun ℓ => by
        simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] }
    (fun g => LinearMap.ext fun v => by
      change b.smoothDualEquiv hcof hρ (ρ g ((ConjSpace.equiv V).symm v)) =
        smoothContragredient ρ g (b.smoothDualEquiv hcof hρ ((ConjSpace.equiv V).symm v))
      rw [InvariantPositiveForm.smoothDualEquiv_apply, InvariantPositiveForm.smoothDualEquiv_apply,
        InvariantPositiveForm.toSmoothDual_apply_action])

end Degree

end Langlands.Plancherel
