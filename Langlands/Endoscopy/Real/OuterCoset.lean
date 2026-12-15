import Langlands.Representation.Twist.Definitions
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-! # Simultaneous twists on the two extension fibres -/

noncomputable section

namespace Langlands.Endoscopy.Real

variable {C A G V : Type*} [Group C] [Group A] [Group G] [AddCommGroup V] [Module ℂ V]

/-- Characters of `C` restricting to the prescribed kernel character. -/
def ComponentExtension (q : C →* A) (η : q.ker →* ℂˣ) :=
  {ρ : C →* ℂˣ // ρ.comp q.ker.subtype = η}

/-- Extensions with the original representation fixed on the nose, on its own space. -/
def SemidirectExtension (α : A →* MulAut G) (π : Representation ℂ G V) :=
  {P : Representation ℂ (G ⋊[α] A) V // P.comp SemidirectProduct.inl = π}

variable {q : C →* A} {η : q.ker →* ℂˣ} {α : A →* MulAut G} {π : Representation ℂ G V}

/-- Multiply by the pullback of `χ` along the component projection. -/
def ComponentExtension.twist (ρ : ComponentExtension q η) (χ : A →* ℂˣ) :
    ComponentExtension q η :=
  ⟨(χ.comp q) * ρ.val, by
    ext k
    change ((χ (q k) * ρ.val k : ℂˣ) : ℂ) = (η k : ℂ)
    rw [show q k = 1 from k.property, map_one, one_mul]
    exact congrArg Units.val (DFunLike.congr_fun ρ.property k)⟩

/-- Tensor by the same character pulled back to the semidirect product. -/
def SemidirectExtension.twist (P : SemidirectExtension α π) (χ : A →* ℂˣ) :
    SemidirectExtension α π :=
  ⟨Langlands.twist (χ.comp SemidirectProduct.rightHom) P.val, by
    apply MonoidHom.ext
    intro g
    change (χ 1 : ℂ) • P.val (SemidirectProduct.inl g) = π g
    rw [map_one, Units.val_one, one_smul]
    exact DFunLike.congr_fun P.property g⟩

/-- A labelling of representation extensions by component extensions that respects twists. -/
def IsEquivariantMatching (M : ComponentExtension q η → SemidirectExtension α π) : Prop :=
  ∀ (ρ : ComponentExtension q η) (χ : A →* ℂˣ), M (ρ.twist χ) = (M ρ).twist χ

/-- Operator on the component of `s⁻¹` weighted by the dual character at `s⁻¹`,
that is, by the original character at `s`. -/
def weightedCosetOperator (ρ : ComponentExtension q η) (P : SemidirectExtension α π)
    (s : C) (g : G) : Module.End ℂ V :=
  (ρ.val s : ℂ) • P.val ⟨g, q (s⁻¹)⟩

/-- Equality of the weighted operators and of the scalar evaluations obtained with
any linear functional, both for individual terms and for finite sums on one coset. -/
def SameCosetEvaluations (ρ σ : ComponentExtension q η) (P Q : SemidirectExtension α π)
    (s : C) : Prop :=
  (∀ g : G, weightedCosetOperator ρ P s g = weightedCosetOperator σ Q s g) ∧
  ∀ L : Module.End ℂ V →ₗ[ℂ] ℂ,
    (∀ g : G, (ρ.val s : ℂ) * L (P.val ⟨g, q (s⁻¹)⟩) =
      (σ.val s : ℂ) * L (Q.val ⟨g, q (s⁻¹)⟩)) ∧
    ∀ (t : Finset G) (b : G → ℂ),
      (ρ.val s : ℂ) * L (∑ g ∈ t, b g • P.val ⟨g, q (s⁻¹)⟩) =
      (σ.val s : ℂ) * L (∑ g ∈ t, b g • Q.val ⟨g, q (s⁻¹)⟩)

end Langlands.Endoscopy.Real
