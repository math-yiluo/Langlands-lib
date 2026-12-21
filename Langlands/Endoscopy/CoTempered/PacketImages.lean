import Langlands.Endoscopy.CoTempered.PairedCoordinates
import Langlands.Endoscopy.CoTempered.TensorImage

/-! # The two images over the packet parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification PairedExtension GenericIntertwining Parameter
open Mixed Mixed.UpperSeries Aubert.General
open scoped TensorProduct

universe u v w i g r o a j t h l
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

namespace Mixed.UpperSeries
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {P₁ P₀ I : Series.{g,r,0} ℂ K}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type h} [AddCommGroup X] [Module ℂ X] {Y : Type l} [AddCommGroup Y] [Module ℂ Y]
  {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] Y} {e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y}

/-- Evaluate the inner embedding at the identity, in the coordinates of the
direct induction. -/
def TensorImage.atIdentity {s : ℂ} (C : TensorImage P₁ P₀ I s q p e) :
    I.A →ₗ[ℂ] P₀.A where
  toFun u := C.value ((C.j u).1.1 1)
  map_add' := by intros; rw [map_add]; exact map_add C.value _ _
  map_smul' := by intros; rw [map_smul]; exact map_smul C.value _ _

variable [SecondCountableTopology G]

/-- On the exponent line the two tensor quotients stay fixed, even as the
representations vary. For compact restriction only the inner embedding at
the identity needs to be independent of the twist. -/
structure TensorLine (P₁ P₀ I : Series.{g,r,0} ℂ K)
    (R : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act)
    (q : V →ₗ[ℂ] X) (p : T →ₗ[ℂ] Y) (e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y) where
  tensor : ∀ s, TensorImage P₁ P₀ I s q p e
  long : ∀ s, (tensor s).target.toIntertwiningMap.comp
    ((Refinement.induce (tensor s).J).comp (tensor s).source.toIntertwiningMap) = R s
  constant : ∀ s x y, (tensor s).atIdentity (e.symm (x ⊗ₜ[ℂ] y)) =
    (tensor 0).atIdentity (e.symm (x ⊗ₜ[ℂ] y))

variable {R : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act}
  (C : TensorLine P₁ P₀ I R q p e)

theorem TensorLine.eval (s : ℂ) (z : I.A) :
    (C.tensor s).atIdentity z = (C.tensor 0).atIdentity z := by
  have h : (C.tensor s).atIdentity.comp e.symm.toLinearMap =
      (C.tensor 0).atIdentity.comp e.symm.toLinearMap := TensorProduct.ext' (C.constant s)
  have hh := LinearMap.congr_fun h (e z)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hh

def TensorLine.image [T2Space G]
    (hq : Function.Surjective q) (hp : Function.Surjective p) : Image P₁ P₀ I R :=
  Image.ofInner (fun s => (C.tensor s).inner hq hp) C.long (C.tensor 0).atIdentity C.eval

end Mixed.UpperSeries

namespace PacketSeries
variable {W : Type u} [Group W] [TopologicalSpace W]
  {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
  {C : PacketTable.{u,v,w,i,g,r,o} K'} {x : Key K} {y : Key K'}
  {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] [SecondCountableTopology G.X]
  {D : C.Transfers.{u,v,w,i,g,r,o,a}} {U : OpenSubgroup G.X}
  {M : Model B x G (D.gl y).glGroup (D.gl y).rep} {c : (B.packet x).Support}
  (I : Series.{g,r,0} ℂ U) (w₁ : Lift I.D I.D)
  (L : LeviCoordinates (I.family 0) (I.modelLift w₁)
    (PairedExtension.levi B x (D.gl y).rep c) M.w)
  (S : Standard D y) {T : Type j} [AddCommGroup T] [Module ℂ T]
  (q₀ : T →ₗ[ℂ] (B.group x).model c.val)
  {b : ℕ+} {k : ℕ} (A : UpperSeries.{g,r} b k U) (e : Fin k → ℝ)

/-- Two inner tensor factorizations and the intertwiner between the two
source inductions in the maximal Levi. The twist on the GL factor is the
one attached to the chosen standard projection. -/
structure Columns where
  onto : Function.Surjective q₀
  left : TensorLine (A.P₁.onLine e) (A.P₀.onLine e) I
    (fun s => A.long (exponents b e s)) S.q.toLinearMap q₀ L.value
  right : TensorLine (A.wP₁.onLine e) (A.wP₀.onLine e) (I.translate w₁)
    (fun s => A.long' (exponents b e s)) S.q.toLinearMap q₀ L.value
  change : ((right.tensor 0).S.inside (right.tensor 0).A).representation.Equiv
    ((left.tensor 0).S.inside (left.tensor 0).A).representation
  pure : ∀ v t, (left.tensor 0).domain (change ((right.tensor 0).domain.symm (v ⊗ₜ[ℂ] t))) =
    S.T.op v ⊗ₜ[ℂ] t

namespace Columns
variable {I w₁ L S q₀ A e} (H : Columns I w₁ L S q₀ A e)
  (F : ∀ s, (I.induced s).act.IntertwiningMap ((I.translate w₁).induced s).act)

def images : A.Images e where
  I := I
  w := w₁
  left := H.left.image S.projection.2.1 H.onto
  right := H.right.image S.projection.2.1 H.onto
  maximal := F
  atOne := (H.left.tensor 0).middle (H.right.tensor 0) H.change

def slices : (H.images F).diagram.Slices L S q₀ :=
  WeylDiagram.Slices.ofTensor (H.images F).diagram L S q₀ H.onto
    (H.left.tensor 0) (H.right.tensor 0) H.change H.pure rfl rfl rfl

end Columns
end PacketSeries
end Langlands.Endoscopy.CoTempered.MainDiagram
