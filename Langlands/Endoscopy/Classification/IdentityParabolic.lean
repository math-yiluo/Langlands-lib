import Langlands.Endoscopy.Classification.OperatorTests
import Langlands.Representation.Induction.SingleBlock
import Langlands.Representation.Induction.Equivalences

/-! # Evaluation and descent at the identity parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Induction
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a b

namespace ParabolicModel
variable {G H : Type g} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- The full subgroup, with the identity residual coordinate and trivial half-modulus. -/
structure IsIdentity (P : ParabolicModel G (H × G)) : Prop where
  full : P.P = ⊤
  residual : ∀ p : P.P, (P.project p).2 = (p : G)
  half : ∀ p : P.P, P.half.toMonoidHom p = 1

variable [IsTopologicalGroup G] [Subsingleton H] {P : ParabolicModel G (H × G)}
    {U : Type b} [AddCommGroup U] [Module ℂ U] {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- Evaluation at the identity, followed by contraction with the trivial factor. -/
theorem IsIdentity.evaluation (h : P.IsIdentity) (σ : Representation ℂ H U)
    (e : U ≃ₗ[ℂ] ℂ) (ρ : Representation ℂ G V) (hs : IsSmooth ρ) :
    Nonempty (ρ.Equiv (P.ind (BinaryTensor.external σ ρ))) ∧
      ∀ y, ∃ f : SmoothFunctions P.P (twist P.half.toMonoidHom
        ((BinaryTensor.external σ ρ).comp P.project)), f.1.1 1 = y := by
  let l := (TensorProduct.congr e (LinearEquiv.refl ℂ V)).trans (TensorProduct.lid ℂ V)
  let t := twist P.half.toMonoidHom ((BinaryTensor.external σ ρ).comp P.project)
  have he : ∀ p : P.P, l.toLinearMap.comp (t p) = (ρ p.val).comp l.toLinearMap := by
    intro p
    apply TensorProduct.ext'
    intro u v
    change l ((P.half.toMonoidHom p : ℂ) •
      (σ (P.project p).1 u ⊗ₜ[ℂ] ρ (P.project p).2 v)) = ρ p.val (l (u ⊗ₜ[ℂ] v))
    rw [h.half, h.residual, Subsingleton.elim (P.project p).1 (1 : H), map_one]
    simp [l]
  let E : t.Equiv (ρ.comp P.P.subtype) := Representation.Equiv.mk l he
  let A := (smoothInducedEquiv P.P E).trans
    (smoothInducedTopEquiv P.P h.full (ρ.comp P.P.subtype) ρ (fun _ => rfl) hs)
  refine ⟨⟨A.symm⟩,fun y => ?_⟩
  obtain ⟨f,hf⟩ := A.toLinearEquiv.surjective (l y)
  exact ⟨f,l.injective hf⟩

end ParabolicModel

namespace PacketTable.Transfers.Operators
open Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K}

/-- The residual law on sections forces the scalar on the entire inducing space. -/
theorem Descent.wholeModel (d : R.Descent (whole B x))
    (h : (R.model (whole B x)).IsIdentity) : R.WholeModel x := by
  let p := whole B x
  let T := R.linear
  let U := fun j : Fin p.t => (T.group (B.C.dim (p.gl j))).model (T.rep (p.gl j))
  let σ := FiniteTensor.external fun j => (U j).representation
  have : IsEmpty (Fin p.t) := ⟨fun j => Fin.elim0 j⟩
  let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun j => U j) (Fin p.t)
  have ev (c : (B.packet x).Support) := h.evaluation σ e
    ((B.group x).model c.val).representation ((B.group x).model c.val).isSmooth
  refine ⟨fun c => (ev c).1, d.unit, ?_⟩
  intro j s y
  let c := (B.packet x).toSupport j
  obtain ⟨f,rfl⟩ := (ev c).2 y
  have he := congrArg (fun z : R.Space p c => z.1.1 1) (d.residual j s f)
  exact (congrArg (R.extension p 1 ((B.P x).family.centralRelations.mkQ s) c).toLinearEquiv
    (d.unit c f 1).symm).trans he

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
