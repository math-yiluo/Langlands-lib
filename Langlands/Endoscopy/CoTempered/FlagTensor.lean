import Langlands.Endoscopy.CoTempered.FlagSlices

/-! # The tensor quotient and the value of a long map on pure slices -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining
open scoped TensorProduct
universe g r v t a b
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G}
  {P P₀ I : Series.{g,r,0} ℂ K}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {Y : Type b} [AddCommGroup Y] [Module ℂ Y]

/-- Coordinates of the inner standard induction and the maximal inducing
module. All four actions are pulled back to the outer Levi. -/
structure TensorQuotient (H : Inside P I) (q : V →ₗ[ℂ] X) (p : T →ₗ[ℂ] Y)
    (e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y) where
  domain : ∀ s, H.moduleAt s ≃ₗ[ℂ] V ⊗[ℂ] T
  gl : ℂ → Representation ℂ I.D.M V
  residual : ℂ → Representation ℂ I.D.M T
  glImage : ℂ → Representation ℂ I.D.M X
  residualImage : ℂ → Representation ℂ I.D.M Y
  standard : ∀ s m u z, (H.moduleAt s).representation m ((domain s).symm (u ⊗ₜ[ℂ] z)) =
    (domain s).symm (gl s m u ⊗ₜ[ℂ] residual s m z)
  outer : ∀ s m x y, I.family s m (e.symm (x ⊗ₜ[ℂ] y)) =
    e.symm (glImage s m x ⊗ₜ[ℂ] residualImage s m y)
  gl_map : ∀ s m u, q (gl s m u) = glImage s m (q u)
  residual_map : ∀ s m z, p (residual s m z) = residualImage s m (p z)

namespace TensorQuotient
variable {H : Inside P I} {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] Y} {e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y}
  (C : TensorQuotient H q p e)

/-- The equivariant inner map in tensor coordinates. -/
def projection (s : ℂ) : (H.moduleAt s).representation.IntertwiningMap (I.family s) where
  toLinearMap := e.symm.toLinearMap.comp ((TensorProduct.map q p).comp (C.domain s).toLinearMap)
  isIntertwining' := by
    intro m
    apply LinearMap.ext
    intro f
    obtain ⟨w,rfl⟩ := (C.domain s).symm.surjective f
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']
    | tmul u z =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, C.standard,
        LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, C.gl_map, C.residual_map, C.outer]

theorem onto (hq : Function.Surjective q) (hp : Function.Surjective p) (s : ℂ) :
    Function.Surjective (C.projection s) :=
  e.symm.surjective.comp ((TensorProduct.map_surjective (g := q) (g' := p) hq hp).comp
    (C.domain s).surjective)

variable [SecondCountableTopology G]

abbrev quotient (s : ℂ) := H.quotient s (C.projection s)

def slice (s : ℂ) (x : G) : (P.induced s).Sec →ₗ[ℂ] V ⊗[ℂ] T :=
  (C.domain s).toLinearMap.comp (H.slice s x)

theorem slice_onto (s : ℂ) : Function.Surjective (C.slice s 1) :=
  (C.domain s).surjective.comp (H.slice_onto s)

theorem quotient_apply (s : ℂ) (f : (P.induced s).Sec) (x : G) :
    e ((C.quotient s f).1.1 x) = TensorProduct.map q p (C.slice s x f) :=
  e.apply_symm_apply _

variable (R : ∀ s, (P.induced s).act.IntertwiningMap (P₀.induced s).act)
  (value : I.A →ₗ[ℂ] P₀.A)

/-- Test the actual long integral at one on sections whose inner slice
is a pure tensor. The inner slice can be zero. -/
def PureTest : Prop := ∀ s f u z, C.slice s 1 f = u ⊗ₜ[ℂ] z →
  (R s f).1.1 1 = value (e.symm (q u ⊗ₜ[ℂ] p z))

theorem evaluation (h : C.PureTest R value) (s : ℂ) (f : (P.induced s).Sec) :
    (R s f).1.1 1 = value ((C.quotient s f).1.1 1) := by
  rw [← e.symm_apply_apply ((C.quotient s f).1.1 1), C.quotient_apply]
  generalize hx : C.slice s 1 f = x
  induction x using TensorProduct.inductionOn generalizing f with
  | tmul u z => rw [TensorProduct.map_tmul]; exact h s f u z hx
  | add x y ihx ihy =>
    obtain ⟨g,hg⟩ := C.slice_onto s x
    have hk : C.slice s 1 (f - g) = y := by rw [map_sub, hx, hg, add_sub_cancel_left]
    rw [← add_sub_cancel g f, map_add]
    change (R s g).1.1 1 + (R s (f - g)).1.1 1 = _
    rw [ihx _ hg, ihy _ hk, map_add, map_add, map_add]
    rfl

/-- The image uses the two prescribed projections on every slice. -/
def image (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hv : Detects I value) (h : C.PureTest R value) : Image P P₀ I R :=
  Image.ofEvaluation R C.quotient value (fun s => H.quotient_onto _ _ (C.onto hq hp s))
    hv (C.evaluation R value h)

variable {P' : Series.{g,r,0} ℂ K} {w : Lift I.D I.D} {H' : Inside P' (I.translate w)}
  (B : TensorQuotient H' q p e) (U : V ≃ₗ[ℂ] V)
  (gl : ∀ m u, U (B.gl 0 m u) = C.gl 0 m (U u))
  (res : ∀ m z, B.residual 0 m z = C.residual 0 m z)

/-- At zero the identification acts on the standard GL factor and is
the identity on the residual factor. -/
def change : (H'.moduleAt 0).representation.Equiv (H.moduleAt 0).representation := by
  let d := TensorProduct.congr U (LinearEquiv.refl ℂ T)
  refine Representation.Equiv.mk ((B.domain 0).trans (d.trans (C.domain 0).symm)) ?_
  intro m
  apply LinearMap.ext
  intro f
  obtain ⟨u,rfl⟩ := (B.domain 0).symm.surjective f
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    simp only [d, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, B.standard,
      LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      gl, res]
    exact (C.standard 0 m (U x) y).symm

abbrev middle := H.middle H' (C.change B U gl res)

theorem middle_apply (f : (P'.induced 0).Sec) (x : G) :
    C.slice 0 x (C.middle B U gl res f) =
      TensorProduct.map U.toLinearMap LinearMap.id (B.slice 0 x f) := by
  change C.domain 0 (H.slice 0 x (H.middle H' (C.change B U gl res) f)) = _
  rw [H.middle_slice]
  exact (C.domain 0).apply_symm_apply _

end TensorQuotient
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
