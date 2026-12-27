import Langlands.Endoscopy.CoTempered.SortedCharts

/-! # The sorted inducing extension under refinement -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Induction.BinaryTensor GenericIntertwining Aubert.General
open scoped TensorProduct
universe u g r i o
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option quotPrecheck false

namespace Series
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
  {Q : Parabolic G}

/-- The value map of a change of Levi model at the marked point. -/
def atValue (h : A.D = Q) {π : SmoothRep.{0,g,r} ℂ Q.M}
    (e : (A.atParabolic h).representation.Equiv π.representation) : A.A ≃ₗ[ℂ] π := by
  subst Q
  exact e.toLinearEquiv

theorem atValue_eval (h : A.D = Q) {π : SmoothRep.{0,g,r} ℂ Q.M}
    (e : (A.atParabolic h).representation.Equiv π.representation) (f : (A.induced 0).Sec) (x : G) :
    (A.atParabolicEquiv h (π := π) e f).1.1 x = A.atValue h (π := π) e (f.1.1 x) := by
  subst Q
  rfl

end Series

namespace SortedModel.Refined
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  (C : A.Refined Q) {U : OpenSubgroup X.G}

/-- Read the fine section by evaluating the large Levi's inner induction
at the identity after undoing the product coordinates. -/
theorem source_value (f : A.P₂.Sec) (x : X.G) :
    (C.source f).1.1 x = (C.large.symm (f.1.1 x)).1.1 1 := by
  have h : C.full (C.S.expand C.π (C.source f)) = f := by
    change C.full (C.S.expand C.π ((C.S.expand C.π).symm (C.full.symm f))) = f
    rw [Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply]
  have he : C.large ((C.S.expand C.π (C.source f)).1.1 x) = f.1.1 x :=
    (changeValues_eval Q C.model C.large _ x).symm.trans
      (congrArg (fun g : A.P₂.Sec => g.1.1 x) h)
  have hv := (congrArg C.large.symm he).symm.trans
    (C.large.toLinearEquiv.symm_apply_apply _)
  rw [hv]
  exact (C.S.slice_one C.π _ x).symm

namespace Charts
variable {C} {P : Series.{g,max g r,0} ℂ U} {w : Lift P.D P.D} (Z : Charts C P w)

/-- Inducing-space coordinates of the two fine flags. -/
def leftValue : P.A ≃ₗ[ℂ] C.π := P.atValue Z.same (π := C.π) Z.source

def rightValue : (P.translate w).A ≃ₗ[ℂ] Z.π' :=
  (P.translate w).atValue Z.same (π := Z.π') Z.translated

/-- The extension on the inner induction of the coarse Levi. -/
def insideExtension : C.S.inside Z.π' ≃ₗ[ℂ] C.S.inside C.π :=
  Z.large.toLinearEquiv.trans (Z.extension.toLinearEquiv.trans C.large.toLinearEquiv.symm)

def coarseExtension : (A.P.ind ((external A.ρ A.Y.representation).comp
    Z.w.act.symm.toMonoidHom)).Equiv A.P₂.act :=
  Induction.smoothInducedEquiv A.P.P (twistEquiv A.P.half.toMonoidHom
    (Representation.Equiv.mk Z.extension.toLinearEquiv
      (fun p => Z.extension.isIntertwining' (A.P.project p))))

variable (φ : (w.act (P.family 0)).Equiv (P.family 0))

/-- A test on the inner standard module alone. -/
def InnerTest : Prop :=
  ∀ u : C.S.inside Z.π', (Z.insideExtension u).1.1 1 =
    Z.leftValue (φ (Z.rightValue.symm (u.1.1 1)))

omit [SecondCountableTopology X.G] in
/-- The inner test can be checked on the actual GL and residual factors
in the two product coordinates. -/
theorem innerTest_of_pure (h : ∀ (v : A.U) (y : A.Y),
    (C.large.symm (Z.extension (v ⊗ₜ[ℂ] y))).1.1 1 =
      Z.leftValue (φ (Z.rightValue.symm ((Z.large.symm (v ⊗ₜ[ℂ] y)).1.1 1)))) :
    Z.InnerTest φ := by
  let l : C.S.inside C.π →ₗ[ℂ] C.π := ⟨⟨fun x => x.1.1 1,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let r : C.S.inside Z.π' →ₗ[ℂ] Z.π' := ⟨⟨fun x => x.1.1 1,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let e : Z.π' ≃ₗ[ℂ] C.π := Z.rightValue.symm.trans (φ.toLinearEquiv.trans Z.leftValue)
  let a := l.comp (Z.extension.toLinearEquiv.trans C.large.toLinearEquiv.symm).toLinearMap
  let b := e.toLinearMap.comp (r.comp Z.large.toLinearEquiv.symm.toLinearMap)
  have he : a = b := by
    ext v y
    exact h v y
  intro u
  have hu : (C.large.symm (Z.extension (Z.large u))).1.1 1 =
      Z.leftValue (φ (Z.rightValue.symm ((Z.large.symm (Z.large u)).1.1 1))) :=
    LinearMap.congr_fun he (Z.large u)
  rw [Representation.Equiv.symm_apply_apply] at hu
  exact hu

theorem target_value (f : ((P.translate w).induced 0).Sec) (x : X.G) :
    (Z.target f).1.1 x = Z.large ((C.S.expand Z.π'
      ((P.translate w).atParabolicEquiv Z.same (π := Z.π') Z.translated f)).1.1 x) :=
  changeValues_eval Q C.model Z.large _ x

theorem fine_extension (ht : Z.InnerTest φ) (f : ((P.translate w).induced 0).Sec) :
    C.source (Z.coarseExtension (Z.target f)) = Z.fine (P.identify w φ f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [C.source_value]
  let g := (P.translate w).atParabolicEquiv Z.same (π := Z.π') Z.translated f
  let u := (C.S.expand Z.π' g).1.1 x
  have hv : u.1.1 1 = Z.rightValue (f.1.1 x) :=
    (C.S.slice_one Z.π' g x).trans
      ((P.translate w).atValue_eval Z.same (π := Z.π') Z.translated f x)
  change (C.large.symm (Z.extension ((Z.target f).1.1 x))).1.1 1 = _
  rw [Z.target_value]
  have he := ht u
  rw [hv, LinearEquiv.symm_apply_apply] at he
  exact he.trans (P.atValue_eval Z.same (π := C.π) Z.source (P.identify w φ f) x).symm

/-- The full translated identification in the sorted charts is induced
from the same map as on the fine parabolic. -/
theorem identification (ht : Z.InnerTest φ) :
    Z.target.trans (Z.coarseExtension.trans (C.source.trans Z.fine.symm)) = P.identify w φ := by
  ext f : 2
  exact (congrArg Z.fine.symm (Z.fine_extension φ ht f)).trans
    (Z.fine.toLinearEquiv.symm_apply_apply _)

end Charts
end SortedModel.Refined
end Langlands.Endoscopy.CoTempered.MainDiagram
