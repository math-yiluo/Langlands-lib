import Langlands.Representation.RealReductive.VoganLieGrading
import Langlands.Representation.RealReductive.JacquetWeightTransport

/-! # Imaginary values on real gradings in the derived algebra -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {H K : LieSubalgebra ℂ L}
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- Purely imaginary values are required only on Cartan elements that
belong to the derived algebra and give real adjoint gradings. -/
def ImaginaryOnDerived (Λ : Module.Dual ℂ H) : Prop :=
  ∀ (X : H), (X : L) ∈ derivedSeries ℂ L 1 → ∀ B : WeightBasis H,
    RealGrading B X → (Λ X).re = 0

variable [FiniteDimensional ℂ L] {Λ : Module.Dual ℂ H} {μ : Module.Dual ℂ K}
  {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}

private theorem character_eq (hC : IsSplitCartan H) (hp : IsHarishChandraParameter H Λ ψ) :
    highestWeightParameterCharacter hC Λ = ψ := by
  obtain ⟨B,X,hX,h⟩ := hp
  exact AlgHom.ext fun z => eq_of_sub_mem_vermaIdeal hC hX _ _
    (sub_mem_vermaIdeal_parameter hC hX B Λ z) (h z)

/-- The imaginary condition passes to every parameter of the same central
character, including on a different split Cartan. -/
theorem ImaginaryOnDerived.transfer (h : ImaginaryOnDerived μ)
    (hk : IsSplitCartan K) (hm : IsHarishChandraParameter K μ ψ)
    (hh : IsSplitCartan H) (hl : IsHarishChandraParameter H Λ ψ) :
    ImaginaryOnDerived Λ := by
  obtain ⟨e,he,heq,_⟩ := exists_jacquet_identification.{0} hh hk Λ μ
    ((character_eq hh hl).trans (character_eq hk hm).symm)
  let t := e.ofSubalgebras H K he
  intro X hx B hb
  have ht : (t X : L) ∈ derivedSeries ℂ L 1 := by
    apply LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
    exact LieIdeal.mem_map (f := e.toLieHom) hx
  have hB : RealGrading (B.mapLieEquiv e he) (t X) := by
    intro a
    change (B.w a (t.symm (t X))).im = 0
    rw [LieEquiv.symm_apply_apply]
    exact hb a
  rw [← heq]
  exact h _ ht _ hB

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}

/-- An imaginary parameter and nonvanishing for the negative eigenspaces
force exact cancellation of the real parts of the covariance value and
the positive half-sum on the grading element. -/
theorem real_shift_zero (hK : IsSplitCartan K) (hμ : IsHarishChandraParameter K μ ψ)
    (him : ImaginaryOnDerived μ) (hs : ∀ (z : Z) (v : V), lift ℂ π z.val v = ψ z • v)
    (hH : IsSplitCartan H) {B : WeightBasis H} {X : H} (h : RealGrading B X)
    (hd : (X : L) ∈ derivedSeries ℂ L 1) (hx : (X : L) ∈ A)
    (hn : ∀ (x : L) (r : ℝ), r < 0 → ⁅(X : L),x⁆ = (r : ℂ) • x → x ∈ A ∧ χ x = 0)
    (hc : ¬ C.Acyclic A χ) : (χ X).re + (B.rho X X).re = 0 := by
  obtain ⟨Λ,hΛ,he⟩ := C.parameter_of_negative hH h ψ hs hx hn hc
  have hy := him.transfer hK hμ hH hΛ X hd B h
  rwa [he,Complex.add_re] at hy

end Langlands.RealReductive.VoganLieResolution
