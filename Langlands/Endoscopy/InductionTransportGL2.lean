import Langlands.Endoscopy.InductionTransport
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.UpperBruhatCells
import Langlands.Representation.Whittaker.GeneralLinear

/-! # Weyl transport between the two Borels of GL₂ -/

noncomputable section

namespace Langlands.Endoscopy.InductionTransport.GL2

open GeneralLinear Induction Whittaker HarmonicAnalysis Aubert.General.GroupTransport

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- Two singleton diagonal blocks give the upper Borel. -/
abbrev blocks := BlockShape.singletons 2

/-- Use the long permutation matrix, with both antidiagonal entries equal to one. -/
abbrev oppositePair : Exponents.ConjugateBlockPair 2 F.Carrier :=
  ⟨blocks, weylLong 2 F.Carrier⟩

private theorem borel_iff (g : GeneralLinear 2 F.Carrier) :
    g ∈ blocks.parabolic F.Carrier ↔
      weylLong 2 F.Carrier * g * (weylLong 2 F.Carrier)⁻¹ ∈ (oppositePair F).parabolic := by
  rw [(oppositePair F).mem_parabolic_iff]
  change _ ↔ (weylLong 2 F.Carrier)⁻¹ * (weylLong 2 F.Carrier * g * (weylLong 2 F.Carrier)⁻¹) *
    weylLong 2 F.Carrier ∈ blocks.parabolic F.Carrier
  rw [mul_assoc (weylLong 2 F.Carrier) g, inv_mul_cancel_left, inv_mul_cancel_right]

private theorem unipotent_iff (g : GeneralLinear 2 F.Carrier) :
    g ∈ upperUnipotent 2 F.Carrier ↔
      weylLong 2 F.Carrier * g * (weylLong 2 F.Carrier)⁻¹ ∈ lowerUnipotent 2 F.Carrier := by
  change _ ↔ weylLong 2 F.Carrier * (weylLong 2 F.Carrier * g * (weylLong 2 F.Carrier)⁻¹) *
    (weylLong 2 F.Carrier)⁻¹ ∈ upperUnipotent 2 F.Carrier
  simp only [weylLong_inv, ← mul_assoc, weylLong_mul_self, one_mul]
  rw [mul_assoc, weylLong_mul_self, mul_one]

variable {F} (T : F.TopologicalData)
  {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (blocks.Levi F.Carrier) V)

/-- The two normalizing characters are built from the explicit block determinants. -/
def upperHalf : letI := T.topology
    SmoothCharacter ℂ (blocks.parabolic F.Carrier) :=
  letI := T.topology
  ⟨T.parabolicHalfModulus blocks, T.isOpen_ker_parabolicHalfModulus blocks⟩

/-- The opposite character uses the conjugated Levi projection. -/
def lowerHalf : letI := T.topology
    SmoothCharacter ℂ (oppositePair F).parabolic :=
  letI := T.topology
  ⟨T.conjugateParabolicHalfModulus (oppositePair F),
    T.isOpen_ker_conjugateParabolicHalfModulus (oppositePair F)⟩

/-- The target Levi projection reads the diagonal in reversed order. -/
def weylChange :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup 2
    Change (Continuous.innerConjugationEquiv (weylLong 2 F.Carrier)) (upperHalf T) (lowerHalf T)
      (σ.comp (blocks.leviProjection F.Carrier)) (σ.comp (oppositePair F).leviProjection) := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup 2
  refine innerChange (weylLong 2 F.Carrier) (borel_iff F) ?_ ?_
  · exact T.conjugateParabolicHalfModulus_parabolicEquiv (oppositePair F)
  · intro b
    exact congrArg σ ((oppositePair F).leviProjection_parabolicEquiv b)

/-- Conjugation pullback between the actual normalized block inductions. -/
def weylPullback :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup 2
    (T.normalizedParabolicInduced blocks σ).Equiv
      ((T.normalizedConjugateParabolicInduced (oppositePair F) σ).comp
        (MulAut.conj (weylLong 2 F.Carrier)).toMonoidHom) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup 2
  (weylChange T σ).pullback

/-- Left translation by the same matrix with ordinary right action on the target. -/
def weylLeft :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup 2
    (T.normalizedParabolicInduced blocks σ).Equiv
      (T.normalizedConjugateParabolicInduced (oppositePair F) σ) := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup 2
  refine leftTranslation (χ := upperHalf T) (η := lowerHalf T)
    (σ := σ.comp (blocks.leviProjection F.Carrier)) (τ₀ := σ.comp (oppositePair F).leviProjection)
    (weylLong 2 F.Carrier) (borel_iff F) ?_ ?_
  · exact T.conjugateParabolicHalfModulus_parabolicEquiv (oppositePair F)
  · intro b
    exact congrArg σ ((oppositePair F).leviProjection_parabolicEquiv b)

variable (ψ : letI := T.topology
  UnitaryAdditiveCharacter F.Carrier)

/-- The character of the lower unipotent obtained by reading its lower root
coordinate as the upper root coordinate after conjugation. -/
def lowerCharacter : lowerUnipotent 2 F.Carrier →* ℂˣ :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup 2
  (standardCharacter ψ 1).comp
    (subgroupEquiv (Continuous.innerConjugationEquiv (weylLong 2 F.Carrier))
      (unipotent_iff F)).symm.toMonoidHom

/-- In zero-based coordinates the transported character reads entry `(1,0)`. -/
theorem lowerCharacter_apply (n : lowerUnipotent 2 F.Carrier) :
    letI := T.topology
    (lowerCharacter T ψ n : ℂ) = ψ.complex (n.val 1 0) := by
  let := T.topology
  change ψ.complex (∑ i : Fin 1, ((weylLong 2 F.Carrier)⁻¹ * n.val * weylLong 2 F.Carrier)
      i.castSucc i.succ) = _
  rw [Fin.sum_univ_one, weylLong_inv, weylLong_conjugate_entry]
  rfl

/-- Transport on the two concrete Whittaker spaces. -/
def weylWhittaker :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup 2
    functionals (upperUnipotent 2 F.Carrier) (standardCharacter ψ 1)
        (T.normalizedParabolicInduced blocks σ) ≃ₗ[ℂ]
      functionals (lowerUnipotent 2 F.Carrier) (lowerCharacter T ψ)
        (T.normalizedConjugateParabolicInduced (oppositePair F) σ) := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup 2
  refine (weylChange T σ).whittaker (standardCharacter ψ 1) (lowerCharacter T ψ)
    (unipotent_iff F) ?_
  intro n
  let e := subgroupEquiv (Continuous.innerConjugationEquiv (weylLong 2 F.Carrier)) (unipotent_iff F)
  exact congrArg (standardCharacter ψ 1) (e.symm_apply_apply n)

end Langlands.Endoscopy.InductionTransport.GL2
