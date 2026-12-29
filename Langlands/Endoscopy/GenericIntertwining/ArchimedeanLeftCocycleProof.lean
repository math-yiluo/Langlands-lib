import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeftCocycle
import Langlands.Endoscopy.GenericIntertwining.LiftScalarProof

/-! # Proof of the archimedean normalized left translation identity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product

open Langlands.RealReductive LiftScalar

universe u v h

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- Right translation by the product representative is the composite of the two
translations followed by the action of the correction `p.z⁻¹`. -/
theorem apply_rep (ha : a.Carries) (hb : b.Carries) (hw : w.Carries)
    (F : P.normalizedInductionSmooth σ ν) (g : G) :
    F.val (g * w.rep) = σ.action p.z⁻¹ (F.val (g * b.rep * a.rep)) :=
  (congrArg (fun T => (T F).val g) (p.join_left σ ν ha hb hw)).symm

/-- A scalar correction leaves the transported action unchanged. -/
theorem sameAction_of_scalar (c : ℂ) (hc : ∀ v : σ.Space, σ.action p.z⁻¹ v = c • v) :
    SameAction a b w σ := by
  intro m
  have hz : σ.action (p.z : P.zeroLeviSubgroup) * σ.action p.z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hl : σ.action (w.levi m) * σ.action p.z⁻¹ =
      σ.action p.z⁻¹ * σ.action (a.levi (b.levi m)) := by
    rw [← map_mul, ← map_mul, p.levi_eq]
  apply ContinuousLinearMap.ext
  intro v
  have h1 : σ.action (w.levi m) (σ.action p.z⁻¹ v) =
      σ.action p.z⁻¹ (σ.action (a.levi (b.levi m)) v) :=
    congrArg (fun T => T v) hl
  rw [hc, hc, map_smul] at h1
  have h2 : ∀ u : σ.Space, σ.action (p.z : P.zeroLeviSubgroup) (c • u) = u := by
    intro u
    rw [← hc]
    exact congrArg (fun T => T u) hz
  calc σ.action (a.levi (b.levi m)) v
      = σ.action (p.z : P.zeroLeviSubgroup) (c • σ.action (a.levi (b.levi m)) v) := (h2 _).symm
    _ = σ.action (p.z : P.zeroLeviSubgroup) (c • σ.action (w.levi m) v) := by rw [h1]
    _ = σ.action (w.levi m) v := h2 _

/-- Under a scalar correction and the scalar identity `κ₁ κ₂ = κ c`, the
cocycle relation holds with the identity identification of the target models. -/
theorem leftCocycle_of_scalar (ha : a.Carries) (hb : b.Carries) (hw : w.Carries) (c : ℂ)
    (hc : ∀ v : σ.Space, σ.action p.z⁻¹ v = c • v) (κ₁ κ₂ κ : ℂ) (hκ : κ₁ * κ₂ = κ * c) :
    p.LeftCocycle σ ν ha hb hw κ₁ κ₂ κ := by
  let hσ := p.sameAction_of_scalar σ c hc
  refine ⟨hσ, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  change (w.normalizedLeft σ ν hw κ F).val g =
    (p.cast σ ν hσ (b.normalizedLeft (a.act σ) (a.parameter ν) hb κ₂
      (a.normalizedLeft σ ν ha κ₁ F))).val g
  rw [cast_apply, WeylLift.normalizedLeft_apply, WeylLift.normalizedLeft_apply,
    WeylLift.normalizedLeft_apply, p.apply_rep σ ν ha hb hw, hc, smul_smul, smul_smul,
    mul_comm κ₂ κ₁, hκ]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product

namespace Langlands.Endoscopy.GenericIntertwining

open SmoothModel

/-- AGIKMS, Lemma A.6.1, on smooth induced sections over ℝ and ℂ, from the
scalar identity `liftScalar`. -/
theorem archimedeanLeftCocycle : ArchimedeanLeftCocycleStatement := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p ha hb hw σ ν _ _ _ _ _ _ _ _ _ _ _ _ A C e hAC hz he
  apply p.leftCocycle_of_scalar σ ν ha hb hw ((C.character C.x).toMul : ℂ)
  · intro v
    rw [hz]
    exact he C.x v
  · exact_mod_cast liftScalar A C hAC

end Langlands.Endoscopy.GenericIntertwining
