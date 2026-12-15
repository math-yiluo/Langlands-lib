import Langlands.Endoscopy.GLTwist
import Langlands.TraceFormula.TwistedOrbital

/-! # The split twisted space and conjugacy of its first norm component -/

noncomputable section
namespace Langlands.Endoscopy
open TraceFormula

universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] (τ : H ≃* G)

/-- Exchange the two factors using a chosen isomorphism between them. -/
def splitTwist : G × H ≃* G × H where
  toFun p := (τ p.2, τ.symm p.1)
  invFun p := (τ p.2, τ.symm p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by simp

namespace splitTwist

@[simp] theorem apply (p : G × H) : splitTwist τ p = (τ p.2, τ.symm p.1) := rfl

@[simp] theorem involution (p : G × H) : splitTwist τ (splitTwist τ p) = p := by simp

/-- First coordinate of `δ θ(δ)` with the left factor chosen. -/
def norm (δ : G × H) := δ.1 * τ δ.2

theorem norm_twistedConj (x δ : G × H) :
    norm τ (twistedConj (splitTwist τ) x δ) = x.1⁻¹ * norm τ δ * x.1 := by
  simp [norm, mul_assoc]

/-- Given the first coordinate of a conjugator, the first conjugacy equation
uniquely specifies the second coordinate. -/
theorem conjugator_iff (x δ δ' : G × H) :
    x⁻¹ * δ * splitTwist τ x = δ' ↔
    x.1⁻¹ * norm τ δ * x.1 = norm τ δ' ∧ x.2 = τ.symm (δ.1⁻¹ * x.1 * δ'.1) := by
  constructor
  · intro hx
    refine ⟨(norm_twistedConj τ x δ).symm.trans (congrArg (norm τ) hx), ?_⟩
    rw [← hx]
    apply τ.injective
    simp [mul_assoc]
  · rintro ⟨he, hx⟩
    have hf : (x⁻¹ * δ * splitTwist τ x).1 = δ'.1 := by
      simp [hx, mul_assoc]
    refine Prod.ext hf (τ.injective (mul_left_cancel (a := δ'.1) ?_))
    calc
      _ = norm τ (twistedConj (splitTwist τ) x δ) := by
        change _ = (x⁻¹ * δ * splitTwist τ x).1 * _
        rw [hf, twistedConj_apply]
      _ = _ := (norm_twistedConj τ x δ).trans he

theorem isTwistedConjugate_iff (δ δ' : G × H) :
    IsTwistedConjugate ⊤ (splitTwist τ) δ δ' ↔
      IsTwistedConjugate ⊤ (MonoidHom.id G) (norm τ δ) (norm τ δ') := by
  constructor
  · rintro ⟨x, -, hx⟩
    exact ⟨x.1, Subgroup.mem_top _, ((conjugator_iff τ x δ δ').mp hx).1⟩
  · rintro ⟨y, -, hy⟩
    refine ⟨(y, τ.symm (δ.1⁻¹ * y * δ'.1)), Subgroup.mem_top _, ?_⟩
    exact (conjugator_iff τ _ δ δ').mpr ⟨hy, rfl⟩

/-- First projection identifies the full twisted centralizer with the ordinary
centralizer of the norm, written using the identity twist. -/
def centralizerEquiv (δ : G × H) :
    twistedCentralizer (splitTwist τ) δ ≃* twistedCentralizer (MonoidHom.id G) (norm τ δ) where
  toFun x := ⟨x.val.1, ((conjugator_iff τ _ δ δ).mp x.property).1⟩
  invFun y := ⟨(y.val, τ.symm (δ.1⁻¹ * y.val * δ.1)),
    (conjugator_iff τ _ δ δ).mpr ⟨y.property, rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((conjugator_iff τ _ δ δ).mp x.property).2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem centralizerEquiv_apply (δ : G × H) (x : twistedCentralizer (splitTwist τ) δ) :
    (centralizerEquiv τ δ x).val = x.val.1 := rfl

variable [TopologicalSpace G] [TopologicalSpace H]

theorem continuous (h : Continuous τ) (h' : Continuous τ.symm) : Continuous (splitTwist τ) :=
  (h.comp continuous_snd).prodMk (h'.comp continuous_fst)

/-- The coordinate exchange as a topological group isomorphism. -/
def continuousEquiv (h : Continuous τ) (h' : Continuous τ.symm) : G × H ≃ₜ* G × H where
  toMulEquiv := splitTwist τ
  continuous_toFun := continuous τ h h'
  continuous_invFun := continuous τ h h'

/-- Only the inverse coordinate isomorphism enters the inverse centralizer map. -/
def centralizerContinuousEquiv [ContinuousMul G] (h' : Continuous τ.symm) (δ : G × H) :
    twistedCentralizer (splitTwist τ) δ ≃ₜ* twistedCentralizer (MonoidHom.id G) (norm τ δ) where
  toMulEquiv := centralizerEquiv τ δ
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk
    (h'.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const))).subtype_mk _

end splitTwist

variable (n : ℕ) (F : Type u) [Field F]

/-- Mok's signed involution at a split place, in the two projection coordinates. -/
def splitGLTwist : GeneralLinear n F × GeneralLinear n F ≃* GeneralLinear n F × GeneralLinear n F :=
  splitTwist (glTwist (1 : F ≃ₐ[F] F) n (one_mul _))

theorem splitGLTwist_apply (p : GeneralLinear n F × GeneralLinear n F) :
    splitGLTwist n F p = (Shimura.KottwitzDual.twist n F p.2, Shimura.KottwitzDual.twist n F p.1) := by
  change (glTwist (1 : F ≃ₐ[F] F) n (one_mul _) p.2,
    glTwist (1 : F ≃ₐ[F] F) n (one_mul _) p.1) = _
  simp only [glTwist_one]

/-- The split signed involution for topological matrix groups. -/
def splitGLTwistContinuous [TopologicalSpace F] [IsTopologicalRing F] :
    GeneralLinear n F × GeneralLinear n F ≃ₜ* GeneralLinear n F × GeneralLinear n F :=
  let e := glTwistContinuous (1 : F ≃ₐ[F] F) n (one_mul _) continuous_id
  splitTwist.continuousEquiv e.toMulEquiv e.continuous e.symm.continuous

@[simp] theorem splitGLTwistContinuous_apply [TopologicalSpace F] [IsTopologicalRing F]
    (x : GeneralLinear n F × GeneralLinear n F) : splitGLTwistContinuous n F x = splitGLTwist n F x := rfl

end Langlands.Endoscopy
