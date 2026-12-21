import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.ReductiveRealizationHarishChandraSpace
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Representation.Whittaker.Algebraic

/-! # Smooth real reductive induction and the two Whittaker equations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}

/-- The maps on both factors of the Levi are in the direction of pullback. -/
structure WeylLift (P Q : ParabolicPair R) where
  rep : G
  levi : Q.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup
  split : Q.splitPart ≃ₗ[ℝ] P.splitPart
  conjM : ∀ m, (levi m : G) = rep⁻¹ * (m : G) * rep
  conjA : ∀ X, P.coverA (MonoidHom.id G) (split X) = rep⁻¹ * Q.coverA (MonoidHom.id G) X * rep

abbrev Ind (P : ParabolicPair R) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : Representation ℂ G (P.normalizedInductionSmooth σ ν) :=
  P.normalizedInductionTranslation σ ν

namespace WeylLift

variable (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : P.ComplexDual)

abbrev act : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup :=
  σ.comap w.levi.toMonoidHom w.levi.continuous

def parameter : Q.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp w.split.toLinearMap

abbrev Operator := (Ind P σ ν).IntertwiningMap (Ind Q (w.act σ) (w.parameter ν))

/-- Extra conditions when the parabolic itself is carried to the target. -/
structure Carries : Prop where
  radical : ∀ n : Q.coverN (MonoidHom.id G), w.rep⁻¹ * (n : G) * w.rep ∈ P.coverN (MonoidHom.id G)
  rho : ∀ X, P.rho (w.split X) = Q.rho X

private theorem smooth_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : G → V} (h : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F) (a : G) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) (fun g => F (g * a)) := by
  obtain ⟨D, hd, hcont, hder⟩ := h
  let φ := R.adjoint a⁻¹
  refine ⟨fun l g => D (l.map φ) (g * a), ?_, ?_, ?_⟩
  · simp [hd]
  · exact fun l => (hcont _).comp (continuous_id.mul continuous_const)
  · intro X l g
    have he (t : ℝ) : g * R.coverOneParameter (MonoidHom.id G) X (.ofAdd t) * a =
        g * a * R.coverOneParameter (MonoidHom.id G) (φ X) (.ofAdd t) := by
      rw [RealReductiveGroup.coverOneParameter, RealReductiveGroup.coverOneParameter,
        ParabolicPair.oneParameterLift_id_apply, ParabolicPair.oneParameterLift_id_apply,
        ← map_smul,
        R.exp_adjoint_apply]
      group
    simpa only [List.map_cons, he] using hder (φ X) (l.map φ) (g * a)

private theorem carry_mem (h : w.Carries) (F : P.normalizedInductionSmooth σ ν) :
    (fun g => F.val (g * w.rep)) ∈ Q.normalizedInductionSmooth (w.act σ) (w.parameter ν) := by
  refine ⟨smooth_right F.property.1 w.rep, ?_⟩
  intro g m X n
  let m' : P.coverM (MonoidHom.id G) := ⟨w.levi (Q.coverMIdHom m), (w.levi (Q.coverMIdHom m)).property⟩
  let n' : P.coverN (MonoidHom.id G) := ⟨_, h.radical n⟩
  have hm : (m' : G) = w.rep⁻¹ * (m : G) * w.rep := w.conjM (Q.coverMIdHom m)
  have he : g * (m : G) * Q.coverA (MonoidHom.id G) X * (n : G) * w.rep =
      g * w.rep * (m' : G) * P.coverA (MonoidHom.id G) (w.split X) * (n' : G) := by
    rw [hm, w.conjA]
    change _ = _ * (w.rep⁻¹ * (n : G) * w.rep)
    group
  dsimp only
  rw [he, F.property.2, h.rho]
  change _ = Complex.exp (-(ν (w.split X) + (Q.rho X : ℂ))) •
    σ.action (w.levi (Q.coverMIdHom m⁻¹)) (F.val (g * w.rep))
  rw [map_inv Q.coverMIdHom m, map_inv w.levi (Q.coverMIdHom m)]
  rfl

/-- Under inversion of the argument, the source's left translation by `w`
becomes right translation of the Library smooth section by `w`. -/
def left (h : w.Carries) : w.Operator σ ν where
  toLinearMap :=
    { toFun := fun F => ⟨_, w.carry_mem σ ν h F⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' a := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext g
    exact congrArg F.val (mul_assoc a⁻¹ g w.rep).symm

theorem left_apply (h : w.Carries) (F : P.normalizedInductionSmooth σ ν) (g : G) :
    (w.left σ ν h F).val g = F.val (g * w.rep) := rfl

variable {U : Subgroup G} {χ : U →* ℂˣ}

def WhittakerEquation (T : w.Operator σ ν) (Ω : Whittaker.functionals U χ (Ind P σ ν))
    (Ωw : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))) : Prop :=
  Ωw.val.comp T.toLinearMap = Ω.val

def ExceptionalEquation (ε : WeylLift P S) (h : ε.Carries) (T : w.Operator σ ν)
    (Ωε : Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter ν)))
    (Ωw : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))) : Prop :=
  Ωw.val.comp T.toLinearMap = Ωε.val.comp (ε.left σ ν h).toLinearMap

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
