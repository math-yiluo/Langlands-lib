import Langlands.Endoscopy.CoTempered.LeviCoordinates
import Langlands.Endoscopy.CoTempered.WeylSeries
import Langlands.Endoscopy.CoTempered.PairedDescent
import Langlands.Endoscopy.CoTempered.SortedModel

/-! # The translated diagram and its paired product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification PairedExtension GenericIntertwining Parameter
open Induction.BinaryTensor
open scoped TensorProduct

universe u v w i g r o a t s

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

namespace Series
variable {K : OpenSubgroup G} (Y : Series.{g,r,0} ℂ K) (w : Lift Y.D Y.D)
  {N : Type g} [Group N] [TopologicalSpace N] {Q : ParabolicModel G N}
  {V : Type s} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ N V} {v : Q.Lift}
  (L : LeviCoordinates (Y.family 0) (Y.modelLift w) σ v) (A : ParabolicModel.Operator σ v)

/-- Read the operator transported from product coordinates on the two
compact series at zero. -/
def normalized : (Y.induced 0).act.IntertwiningMap ((Y.translate w).induced 0).act :=
  (L.operator A).normalized

set_option maxHeartbeats 1300000 in
def extension : ((Y.translate w).induced 0).act.Equiv (Y.induced 0).act := L.identify A

def target : ((Y.translate w).induced 0).act.Equiv (Q.ind (σ.comp v.act.symm.toMonoidHom)) :=
  L.target

theorem normalized_injective : Function.Injective (Y.normalized w L A) ↔
    Function.Injective A.normalized := L.injective_iff A

set_option maxHeartbeats 900000 in
theorem selfMap (f) :
    L.source (Y.extension w L A (Y.normalized w L A f)) = A.selfMap (L.source f) :=
  L.selfMap A f

set_option maxHeartbeats 900000 in
theorem eval_extension (f) (z : G) :
    (L.source (Y.extension w L A f)).1.1 z = A.extension ((Y.target w L f).1.1 z) :=
  L.identify_eval A f z

theorem eval_target (f) (z : G) :
    (Y.target w L f).1.1 z = L.value (f.1.1 z) := L.translatedEval f z

theorem apply_normalized (f) :
    Y.target w L (Y.normalized w L A f) = A.normalized (L.source f) := L.normalized A f

end Series

section
variable {P I P' I' : Inducing.{g,r} G} (C : Column P I)
    (a : P'.act.Equiv P.act) (b : I'.act.Equiv I.act)

/-- Adopt the product model of the source and the designated model of
the image while retaining both intermediate standard inductions. -/
def Column.change (C : Column P I) (a : P'.act.Equiv P.act) (b : I'.act.Equiv I.act) :
    Column P' I' where
  P₁ := C.P₁
  P₀ := C.P₀
  reorder := C.reorder.comp a.toIntertwiningMap
  quotient := b.symm.toIntertwiningMap.comp C.quotient
  onto := b.toLinearEquiv.symm.surjective.comp C.onto
  includeImage := C.includeImage.comp b.toIntertwiningMap
  injective := C.injective.comp b.toLinearEquiv.injective

omit [LocallyCompactSpace G] in
theorem Column.change_vertical (f) :
    b ((C.change a b).vertical f) = C.vertical (a f) :=
  b.toLinearEquiv.apply_symm_apply _

end

/-- Realize both right-hand inductions by Weyl translation. The middle
identification is the one used for the quotient and the reordering. -/
structure WeylDiagram (K : OpenSubgroup G) where
  P₂ : Series.{g,r,0} ℂ K
  I : Series.{g,r,0} ℂ K
  w₂ : Lift P₂.D P₂.D
  w : Lift I.D I.D
  left : CompactColumn P₂ I
  right : CompactColumn (P₂.translate w₂) (I.translate w)
  sorted : ∀ s, (P₂.induced s).act.IntertwiningMap ((P₂.translate w₂).induced s).act
  maximal : ∀ s, (I.induced s).act.IntertwiningMap ((I.translate w).induced s).act
  atOne : (right.P₁.induced 0).act.Equiv (left.P₁.induced 0).act

namespace WeylDiagram
variable {K : OpenSubgroup G} (D : WeylDiagram.{g,r} K)

def compact : CompactDiagram.{g,r} K :=
  ⟨D.P₂, D.I, D.P₂.translate D.w₂, D.I.translate D.w, D.left, D.right, D.sorted, D.maximal⟩

def identify
    (e₂ : ((D.P₂.translate D.w₂).induced 0).act.Equiv (D.P₂.induced 0).act)
    (e : ((D.I.translate D.w).induced 0).act.Equiv (D.I.induced 0).act) :
    (D.compact.fiber 0).Identification := ⟨e₂, D.atOne, e⟩

end WeylDiagram
end

namespace WeylDiagram
variable {W : Type u} [Group W] [TopologicalSpace W]
  {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
  {C : PacketTable.{u,v,w,i,g,r,o} K'} {x : Key K} {y : Key K'}
  {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] {D : C.Transfers.{u,v,w,i,g,r,o,a}}
  {U : OpenSubgroup G.X} (F : WeylDiagram.{g,r} U)
  {M : Model B x G (D.gl y).glGroup (D.gl y).rep} {c : (B.packet x).Support}
  (L : LeviCoordinates (F.I.family 0) (F.I.modelLift F.w) (levi B x (D.gl y).rep c) M.w)
  {T : Type t} [AddCommGroup T] [Module ℂ T]

/-- In the induction in stages, evaluate at an outer argument and apply
both inducing quotients. Only the standard GL factor changes under the
identification at the middle parabolic. -/
structure Slices (S : Standard D y) (q₀ : T →ₗ[ℂ] (B.group x).model c.val) where
  slice : G.X → (F.left.P₁.induced 0).Sec →ₗ[ℂ] S.V ⊗[ℂ] T
  translatedSlice : G.X → (F.right.P₁.induced 0).Sec →ₗ[ℂ] S.V ⊗[ℂ] T
  left : ∀ f z, L.value ((F.left.quotient 0 f).1.1 z) =
    TensorProduct.map S.q.toLinearMap q₀ (slice z f)
  right : ∀ f z, L.value ((F.right.quotient 0 f).1.1 z) =
    TensorProduct.map S.q.toLinearMap q₀ (translatedSlice z f)
  atOne : ∀ f z, slice z (F.atOne f) =
    TensorProduct.map S.T.op.toLinearMap LinearMap.id (translatedSlice z f)

variable (e₂ : ((F.P₂.translate F.w₂).induced 0).act.Equiv (F.P₂.induced 0).act)
  (h : F.maximal 0 = F.I.normalized F.w L (M.op c))

include h in
theorem injective (hi : Function.Injective (F.maximal 0)) :
    Function.Injective (M.op c).normalized :=
  (F.I.normalized_injective F.w L (M.op c)).mp (h ▸ hi)

include h in
theorem paired (f) :
    L.source ((F.identify e₂ (F.I.extension F.w L (M.op c))).paired f) = M.paired c (L.source f) := by
  change L.source (F.I.extension F.w L (M.op c) (F.maximal 0 f)) = _
  rw [h]
  exact F.I.selfMap F.w L (M.op c) f

set_option maxHeartbeats 800000 in
/-- Supply all the data for paired descent, including the extension
on sections which need not lie in the image of the normalized map. -/
def pairedModels (h : F.maximal 0 = F.I.normalized F.w L (M.op c))
    {S : Standard D y} {q₀ : T →ₗ[ℂ] (B.group x).model c.val}
    (A : F.Slices L S q₀) : PairedModels (F.identify e₂ (F.I.extension F.w L (M.op c))) M c S q₀ where
  source := L.source
  target := F.I.target F.w L
  normalized := by
    intro f
    change F.I.target F.w L (F.maximal 0 f) = _
    rw [h]
    exact F.I.apply_normalized F.w L (M.op c) f
  extension := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact F.I.eval_extension F.w L (M.op c) f z
  value := L.value
  translatedValue := L.value
  eval := L.eval
  translatedEval := F.I.eval_target F.w L
  slice := A.slice
  translatedSlice := A.translatedSlice
  left := fun f z => (L.eval _ z).trans (A.left f z)
  right := fun f z => (F.I.eval_target F.w L _ z).trans (A.right f z)
  atOne := A.atOne

end WeylDiagram
section
variable {X : StarData.{u,g,r,i,o}} [NonarchimedeanGroup X.G] {U : OpenSubgroup X.G}
  (F : WeylDiagram.{g,r} U) {A : SortedModel X} (T : A.Decomposition)
  (L : LeviCoordinates (F.P₂.family 0) (F.P₂.modelLift F.w₂)
    (external A.ρ A.Y.representation) T.w)

set_option maxHeartbeats 900000 in
/-- Identify the sorted self-map on the full induction, before passing
to the selected standard summand. -/
theorem WeylDiagram.top (h : F.sorted 0 = F.P₂.normalized F.w₂ L T.op)
    (e : ((F.I.translate F.w).induced 0).act.Equiv (F.I.induced 0).act) (f) :
    L.source.symm (T.op.selfMap f) =
      (F.identify (F.P₂.extension F.w₂ L T.op) e).top (L.source.symm f) := by
  apply L.source.toLinearEquiv.injective
  change L.source (L.source.symm (T.op.selfMap f)) =
    L.source (F.P₂.extension F.w₂ L T.op (F.sorted 0 (L.source.symm f)))
  rw [h]
  exact (L.source.toLinearEquiv.apply_symm_apply _).trans
    ((congrArg T.op.selfMap (L.source.toLinearEquiv.apply_symm_apply f).symm).trans
      (F.P₂.selfMap F.w₂ L T.op (L.source.symm f)).symm)

end
end Langlands.Endoscopy.CoTempered.MainDiagram
