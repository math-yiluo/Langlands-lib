import Langlands.Endoscopy.Cover.EndoscopicLabel
import Langlands.Endoscopy.Cover.SectionProduct

/-! # The action and factor set of the corrected matrix section -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Generic Parameter Multiplicative

universe u

section

variable {W Y : Type u} [Group W] [AddCommGroup Y] (B : MatrixLGroup W)
  {j : DualPoints Y →* ComplexGL B.n} {m : W → ComplexGL B.n}

/-- The torus homomorphism with codomain restricted to the dual group. -/
def matrixTorus (hj : ∀ a, j a ∈ B.dual) : DualPoints Y →* B.dual :=
  j.codRestrict B.dual hj

/-- Extension defined by the full subgroup, with surjectivity witnessed by `m`. -/
def matrixRow (hm : ∀ w, (m w, w) ∈ B.group) : GroupExtension B.dual B.group W where
  inl := ((MonoidHom.inl (ComplexGL B.n) W).comp B.dual.subtype).codRestrict B.group
    (fun h => h.property)
  rightHom := (MonoidHom.snd _ _).comp B.group.subtype
  inl_injective := by
    intro h k he
    exact Subtype.ext (congrArg (fun p : B.group => p.val.1) he)
  range_inl_eq_ker_rightHom := by
    apply Subgroup.ext
    rintro ⟨⟨g, σ⟩, hg⟩
    change (∃ h : B.dual, _ = _) ↔ σ = 1
    constructor
    · rintro ⟨h, he⟩
      exact (congrArg (fun p : B.group => p.val.2) he).symm
    · rintro rfl
      exact ⟨⟨g, hg⟩, rfl⟩
  rightHom_surjective w := ⟨⟨(m w,w), hm w⟩, rfl⟩

/-- The section with first coordinate `j(l(w))⁻¹ m(w)` in (3.1.4). -/
def matrixSection (hj : ∀ a, j a ∈ B.dual) (hm : ∀ w, (m w, w) ∈ B.group)
    (l : W → DualPoints Y) : (matrixRow B hm).Section where
  toFun w := ⟨((j (l w))⁻¹ * m w, w), by
    have h := B.group.mul_mem (B.group.inv_mem (show (j (l w), (1 : W)) ∈ B.group from hj _)) (hm w)
    simpa only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul] using h⟩
  rightInverse_rightHom _ := rfl

end

/-- The action of (3.1.2) comes from every lift of the adjoint component.
The factor of the corrected section is the image of the corrected torus cocycle. -/
def MatrixCorrectionStatement : Prop :=
  ∀ {W Y N I : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    [AddCommGroup Y] [AddCommGroup N] {ρ : Representation ℤ W Y} {τ : Representation ℤ W N}
    (f : τ.IntertwiningMap ρ) (e : Module.Basis I ℤ N) (π : W →* Equiv.Perm I)
    (B : MatrixLGroup W) (j : DualPoints Y →* ComplexGL B.n) (m : W → ComplexGL B.n)
    (U : I → ℂ → ComplexGL B.n) (p : HyperCocycle f)
    (hj : ∀ a, j a ∈ B.dual) (hm : ∀ w, (m w, w) ∈ B.group),
    let J := matrixTorus B hj
    let S := matrixRow B hm
    IsEndoscopicLabel f e π j m U p → IsLocallyConstant m →
    (∀ w a, m w * j a * (m w)⁻¹ = j (dualAct ρ w a)) →
    (∀ a i r, j a * U i r * (j a)⁻¹ = U i ((a (ofAdd (f (e i))) : ℂ) * r)) →
    (∀ a, adjointMap f a = 1 → J a ∈ Subgroup.center B.dual) →
    (∃ l : W → DualPoints Y, IsLocallyConstant l ∧ ∀ w, adjointMap f (l w) = HyperCocycle.snd f p w) →
    Topology.IsEmbedding S.inl ∧ Continuous S.rightHom ∧
    ∃! θ : W →* MulAut B.dual, Continuous (fun a : W × B.dual => θ a.1 a.2) ∧
      (∀ w a, θ w (J a) = J (dualAct ρ w a)) ∧
      ∀ l : W → DualPoints Y, IsLocallyConstant l →
        (∀ w, adjointMap f (l w) = HyperCocycle.snd f p w) →
        let s := matrixSection B hj hm l
        Continuous s ∧ (∀ w, S.conjAct (s w) = θ w) ∧
        RootMultiplier U π (fun w => (j (l w))⁻¹ * m w) 1 ∧
        ∀ w v, s w * s v = S.inl (J (correctedFactor ρ (HyperCocycle.fst f p) l w v)) * s (w*v)

end Langlands.Endoscopy.Cover
