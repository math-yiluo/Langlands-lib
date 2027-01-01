import Langlands.Endoscopy.CoTempered.OrderedSections

/-! # Translation of the sections of a packet induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General
universe g r

namespace OrderedSections
variable {G H L : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] {P M U : Subgroup G}
    {A : ParabolicModel H L} {e : G ≃ₜ* H} {d : IsSemidirectDecomposition P M U}
    {hc : IsClosed (U : Set G)} {m : M ≃ₜ* L}

/-- The group identification that carries the two parabolics to each other. -/
private def conjugated (e : G ≃ₜ* H) (k : H) : G ≃ₜ* H :=
  e.trans { toMulEquiv := MulAut.conj k
            continuous_toFun := IsTopologicalGroup.continuous_conj k
            continuous_invFun := (continuous_mul_const k).comp (continuous_const_mul k⁻¹) }

/-- Acting by `k` intertwines pullback along `e` with pullback along its conjugate. -/
private def shift {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (e : G ≃ₜ* H) (k : H) :
    Representation.Equiv (ρ.comp e.toMonoidHom) (ρ.comp (conjugated e k).toMonoidHom) where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom k)
  isIntertwining' g := by
    change ρ k * ρ (e g) = ρ (k * e g * k⁻¹) * ρ k
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]

variable (C : Chart A e d hc m)

/-- Right translation by `k` followed by precomposition with the conjugated chart. -/
private def readSections (X : SmoothRep.{0,g,r} ℂ L) :
    Representation.Equiv ((A.ind X.representation).comp e.toMonoidHom)
      (((normalizedInductionFunctor d hc).obj (SmoothRep.pullback m X)).representation) :=
  (shift (A.ind X.representation) e C.k).trans
    (Induction.precomposeSmoothInducedGroupEquiv (conjugated e C.k)
      (GroupTransport.subgroupEquiv (P := A.P) (Q := P) (conjugated e C.k) C.parabolic).toMulEquiv
      (fun _ => rfl) (fun p => by
        let q : A.P := ⟨C.k * e p * C.k⁻¹, (C.parabolic p).mp p.2⟩
        change (A.half.toMonoidHom q : ℂ) • X.representation (A.project q) =
          ((inductionCharacter U P hc d.le_normalizer).toMonoidHom p : ℂ) •
            X.representation (m (d.projection p))
        rw [show A.project q = _ from C.projection p, show A.half.toMonoidHom q = _ from C.half p]))

private def comparison : Comparison.{g,r} C where
  b := readSections C
  eval X f x := by
    change f.1.1 (C.k * e x * C.k⁻¹ * C.k) = _
    rw [inv_mul_cancel_right]
  self X w T f := by
    -- The induced extension acts pointwise on the translated normalized output.
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl

end OrderedSections

/-- The chart identifies normalized sections and carries the packet self-map to
the normalized operator followed by the induced Levi extension. -/
theorem orderedSections : OrderedSectionsStatement.{g,r} := by
  intro G H L _ _ _ _ _ _ _ _ _ P M U A e d hc m C
  exact ⟨OrderedSections.comparison C⟩

end Langlands.Endoscopy.CoTempered
