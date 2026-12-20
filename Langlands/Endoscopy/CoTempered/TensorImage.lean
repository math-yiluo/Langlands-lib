import Langlands.Endoscopy.CoTempered.LongImage
import Langlands.Representation.Aubert.General.InductionCarrierTransport

/-! # Tensor coordinates for the two long images -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining Aubert.General
open scoped TensorProduct

universe g r v t a b
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {P₁ P₀ I : Series.{g,r,0} ℂ K} {s : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {Y : Type b} [AddCommGroup Y] [Module ℂ Y]

/-- Factorizations into a quotient and an embedding on the two factors of
an inner long operator. The input identities are only on pure tensors. -/
structure TensorImage (P₁ P₀ I : Series.{g,r,0} ℂ K) (s : ℂ)
    (q : V →ₗ[ℂ] X) (p : T →ₗ[ℂ] Y) (e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y) where
  D : OuterParabolic I.D.P I.D.M I.D.N
  S : Refinement D
  R : Refinement D
  A : SmoothRep.{0,g,r} ℂ S.M
  B : SmoothRep.{0,g,r} ℂ R.M
  source : (P₁.induced s).act.Equiv (S.direct A).representation
  target : (R.direct B).representation.Equiv (P₀.induced s).act
  value : B →ₗ[ℂ] P₀.A
  pointwise : ∀ f x, (target f).1.1 x = value (f.1.1 x)
  J : (S.inside A).representation.IntertwiningMap (R.inside B).representation
  j : (I.twisted s).representation.IntertwiningMap (R.inside B).representation
  Z : Type (max g r)
  [addZ : AddCommGroup Z]
  [modZ : Module ℂ Z]
  W : Type (max g r)
  [addW : AddCommGroup W]
  [modW : Module ℂ W]
  i : X →ₗ[ℂ] Z
  k : Y →ₗ[ℂ] W
  hi : Function.Injective i
  hk : Function.Injective k
  domain : S.inside A ≃ₗ[ℂ] V ⊗[ℂ] T
  codomain : R.inside B ≃ₗ[ℂ] Z ⊗[ℂ] W
  long : ∀ v t, codomain (J (domain.symm (v ⊗ₜ[ℂ] t))) = i (q v) ⊗ₜ[ℂ] k (p t)
  embed : ∀ x y, codomain (j (e.symm (x ⊗ₜ[ℂ] y))) = i x ⊗ₜ[ℂ] k y

attribute [instance] TensorImage.addZ TensorImage.modZ TensorImage.addW TensorImage.modW

namespace TensorImage
variable {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] Y} {e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y}
  (C : TensorImage P₁ P₀ I s q p e)

theorem embed_apply (u : I.A) :
    C.codomain (C.j u) = TensorProduct.map C.i C.k (e u) := by
  have h : C.codomain.toLinearMap.comp (C.j.toLinearMap.comp e.symm.toLinearMap) =
      TensorProduct.map C.i C.k := TensorProduct.ext' C.embed
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using! LinearMap.congr_fun h (e u)

theorem injective : Function.Injective C.j := by
  intro x y h
  apply e.injective
  apply TensorProduct.map_injective_of_flat_flat C.i C.k C.hi C.hk
  rw [← C.embed_apply, ← C.embed_apply, h]

def projection : C.S.inside C.A →ₗ[ℂ] I.A :=
  e.symm.toLinearMap.comp ((TensorProduct.map q p).comp C.domain.toLinearMap)

theorem factor (v : C.S.inside C.A) : C.j (C.projection v) = C.J v := by
  have h : C.codomain.toLinearMap.comp (C.J.toLinearMap.comp C.domain.symm.toLinearMap) =
      (TensorProduct.map C.i C.k).comp (TensorProduct.map q p) := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply (TensorProduct.map C.i C.k), TensorProduct.map_tmul,
      TensorProduct.map_tmul]
    exact C.long x y
  apply C.codomain.injective
  rw [C.embed_apply]
  change TensorProduct.map C.i C.k (e (e.symm (TensorProduct.map q p (C.domain v)))) = _
  rw [LinearEquiv.apply_symm_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using! (LinearMap.congr_fun h (C.domain v)).symm

variable (hq : Function.Surjective q) (hp : Function.Surjective p)

include hq hp in
theorem range : Set.range C.J = Set.range C.j := by
  have hs : Function.Surjective C.projection := e.symm.surjective.comp
    ((TensorProduct.map_surjective (g := q) (g' := p) hq hp).comp C.domain.surjective)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, C.factor x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨_, (C.factor z).symm⟩

/-- The inner long image, with the range equality derived on the tensor factors. -/
def inner (hq : Function.Surjective q) (hp : Function.Surjective p) : Inner P₁ P₀ I s :=
  ⟨C.D, C.S, C.R, C.A, C.B, C.source, C.target, C.value, C.pointwise,
    C.J, C.j, C.injective, C.range hq hp⟩

include hq hp in
theorem inner_q (v : C.S.inside C.A) :
    (C.inner hq hp).q v = C.projection v := by
  let B := C.inner hq hp
  have h : B.j.comp B.q = B.J :=
    (LongImage.quotient_exists B.J B.j B.inj B.im).choose_spec.2
  apply C.injective
  rw [C.factor]
  change (B.j.comp B.q) v = B.J v
  rw [h]

variable [SecondCountableTopology G]

def slice (x : G) : (P₁.induced s).Sec →ₗ[ℂ] V ⊗[ℂ] T :=
  C.domain.toLinearMap.comp ((C.S.slice C.A x).comp C.source.toLinearEquiv.toLinearMap)

include hq hp in
theorem quotient (f : (P₁.induced s).Sec) (x : G) :
    e (((C.inner hq hp).quotient f).1.1 x) = TensorProduct.map q p (C.slice x f) := by
  change e ((C.inner hq hp).q (C.S.slice C.A x (C.source f))) = _
  rw [C.inner_q hq hp]
  exact e.apply_symm_apply _

variable {P₁' P₀' : Series.{g,r,0} ℂ K} {w : Lift I.D I.D}
  (C' : TensorImage P₁' P₀' (I.translate w) s q p e)
  (d : (C'.S.inside C'.A).representation.Equiv (C.S.inside C.A).representation)

/-- Compare the two middle inductions by applying the given inner
identification in the same outer parabolic. -/
def middle : (P₁'.induced s).act.Equiv (P₁.induced s).act :=
  (C'.source.trans (C'.S.expand C'.A)).trans
    ((normalizedInductionEquivOfEquiv C.D.split C.D.closedRadical d).trans
      (C.source.trans (C.S.expand C.A)).symm)

set_option maxRecDepth 4096 in
theorem middle_slice (x : G) (f : (P₁'.induced s).Sec) :
    C.slice x (C.middle C' d f) = C.domain (d (C'.S.slice C'.A x (C'.source f))) := by
  let l := C.source.trans (C.S.expand C.A)
  let r := C'.source.trans (C'.S.expand C'.A)
  let a := normalizedInductionEquivOfEquiv C.D.split C.D.closedRadical d
  have h := l.toLinearEquiv.apply_symm_apply (a (r f))
  have hx := congrArg (fun u : (normalizedInductionFunctor C.D.split C.D.closedRadical).obj
    (C.S.inside C.A) => C.domain (u.1.1 x)) h
  exact hx

theorem middle_map (τ : V ≃ₗ[ℂ] V)
    (h : ∀ v t, C.domain (d (C'.domain.symm (v ⊗ₜ[ℂ] t))) = τ v ⊗ₜ[ℂ] t)
    (f : (P₁'.induced s).Sec) (x : G) :
    C.slice x (C.middle C' d f) = TensorProduct.map τ.toLinearMap LinearMap.id (C'.slice x f) := by
  rw [C.middle_slice]
  have he : C.domain.toLinearMap.comp (d.toLinearEquiv.toLinearMap.comp C'.domain.symm.toLinearMap) =
      TensorProduct.map τ.toLinearMap LinearMap.id := TensorProduct.ext' h
  rw [← he]
  change _ = C.domain (d (C'.domain.symm (C'.domain _)))
  rw [LinearEquiv.symm_apply_apply]
  rfl

end TensorImage
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries

namespace Langlands.Endoscopy.CoTempered.MainDiagram.WeylDiagram
open Langlands.Endoscopy.Classification PairedExtension GenericIntertwining Parameter
open Mixed.UpperSeries
universe u v w i g r o a t
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {W : Type u} [Group W] [TopologicalSpace W]
  {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
  {C : PacketTable.{u,v,w,i,g,r,o} K'} {x : Key K} {y : Key K'}
  {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] [SecondCountableTopology G.X] {D : C.Transfers.{u,v,w,i,g,r,o,a}}
  {U : OpenSubgroup G.X} (F : WeylDiagram.{g,r} U)
  {M : Model B x G (D.gl y).glGroup (D.gl y).rep} {c : (B.packet x).Support}
  (L : LeviCoordinates (F.I.family 0) (F.I.modelLift F.w) (levi B x (D.gl y).rep c) M.w)
  {T : Type t} [AddCommGroup T] [Module ℂ T]
  (S : Standard D y) (q₀ : T →ₗ[ℂ] (B.group x).model c.val)

/-- Both long arrows and the identification of the middle inductions
use the same tensor coordinates. The two quotient identifications hold
by definition when the images are formed with `Image.ofInner`. -/
def Slices.ofTensor (hp : Function.Surjective q₀)
    (A : TensorImage F.left.P₁ F.left.P₀ F.I 0 S.q.toLinearMap q₀ L.value)
    (A' : TensorImage F.right.P₁ F.right.P₀ (F.I.translate F.w) 0 S.q.toLinearMap q₀ L.value)
    (d : (A'.S.inside A'.A).representation.Equiv (A.S.inside A.A).representation)
    (hd : ∀ v t, A.domain (d (A'.domain.symm (v ⊗ₜ[ℂ] t))) = S.T.op v ⊗ₜ[ℂ] t)
    (hl : F.left.quotient 0 = (A.inner S.projection.2.1 hp).quotient)
    (hr : F.right.quotient 0 = (A'.inner S.projection.2.1 hp).quotient)
    (hm : F.atOne = A.middle A' d) : F.Slices L S q₀ where
  slice := A.slice
  translatedSlice := A'.slice
  left := by
    intro f z
    rw [hl]
    exact A.quotient S.projection.2.1 hp f z
  right := by
    intro f z
    rw [hr]
    exact A'.quotient S.projection.2.1 hp f z
  atOne := by
    intro f z
    rw [hm]
    exact A.middle_map A' d S.T.op hd f z

end Langlands.Endoscopy.CoTempered.MainDiagram.WeylDiagram
