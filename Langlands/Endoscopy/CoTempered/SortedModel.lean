import Langlands.Endoscopy.CoTempered.SelectedStandard
import Langlands.Endoscopy.CoTempered.PairedExtension

/-! # The staged top induction and the standard summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Induction.BinaryTensor
open scoped TensorProduct

universe u g r i o

variable {X : StarData.{u,g,r,i,o}}

/-- At the parabolic with all positive segments in order, `U` carries
their external product. The zero-exponent representation `Y` contains
the selected tempered representation as a direct summand. -/
structure SortedModel (X : StarData.{u,g,r,i,o}) where
  H : Type g
  [group : Group H]
  [topology : TopologicalSpace H]
  U : Type r
  [add : AddCommGroup U]
  [module : Module ℂ U]
  ρ : Representation ℂ H U
  P : ParabolicModel X.G (H × X.residual.group.X)
  Y : SmoothRep.{0,g,r} ℂ X.residual.group.X
  smooth : IsSmooth (external ρ Y.representation)
  standard : X.std.act.Equiv (P.ind (external ρ X.τ.representation))
  ι : X.τ.representation.IntertwiningMap Y.representation
  pr : Y.representation.IntertwiningMap X.τ.representation
  split : Function.LeftInverse pr ι

attribute [instance] SortedModel.group SortedModel.topology SortedModel.add SortedModel.module

namespace SortedModel

variable (A : SortedModel X)

abbrev P₂ := PairedExtension.ind A.P (external A.ρ A.Y.representation) A.smooth

/-- Induce the identity on every positive segment tensored with a map
on the residual factor. -/
def residualMap {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ X.residual.group.X V} {τ : Representation ℂ X.residual.group.X W}
    (j : σ.IntertwiningMap τ) :
    (A.P.ind (external A.ρ σ)).IntertwiningMap (A.P.ind (external A.ρ τ)) :=
  let f := Representation.IntertwiningMap.id
    (A.ρ.comp (MonoidHom.fst A.H X.residual.group.X))
  let e : Representation.IntertwiningMap (σ.comp (MonoidHom.snd A.H X.residual.group.X))
      (τ.comp (MonoidHom.snd A.H X.residual.group.X)) :=
    ⟨j.toLinearMap, fun x => j.isIntertwining' x.2⟩
  let t := f.tensor e
  let h : Representation.IntertwiningMap ((external A.ρ σ).comp A.P.project)
      ((external A.ρ τ).comp A.P.project) :=
    ⟨t.toLinearMap, fun p => t.isIntertwining' (A.P.project p)⟩
  Induction.smoothInducedMap A.P.P (twistIntertwining A.P.half.toMonoidHom h)

def into : X.std.act.IntertwiningMap A.P₂.act :=
  (A.residualMap A.ι).comp A.standard.toIntertwiningMap

def out : A.P₂.act.IntertwiningMap X.std.act :=
  A.standard.symm.toIntertwiningMap.comp (A.residualMap A.pr)

theorem leftInverse : Function.LeftInverse A.out A.into := by
  intro f
  have h : A.pr.toLinearMap.comp A.ι.toLinearMap = LinearMap.id :=
    LinearMap.ext A.split
  suffices A.residualMap A.pr (A.residualMap A.ι (A.standard f)) = A.standard f by
    change A.standard.symm (A.residualMap A.pr (A.residualMap A.ι (A.standard f))) = f
    rw [this]
    exact A.standard.toLinearEquiv.symm_apply_apply f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let g := (A.standard f).1.1 x
  change TensorProduct.map LinearMap.id A.pr.toLinearMap
    (TensorProduct.map LinearMap.id A.ι.toLinearMap g) = g
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h, LinearMap.id_comp, TensorProduct.map_id]
  rfl

/-- One positive-exponent piece, evaluated in coordinates obtained by
inducing the GL operator inside a larger Levi. -/
structure Piece where
  L : Type g
  [grp : Group L]
  [top : TopologicalSpace L]
  [tg : IsTopologicalGroup L]
  M : Type g
  [grpM : Group M]
  [topM : TopologicalSpace M]
  Q : ParabolicModel L M
  W : Type r
  [addW : AddCommGroup W]
  [modW : Module ℂ W]
  σ : Representation ℂ M W
  w : Q.Lift
  op : ParabolicModel.Operator σ w
  V : Type (max g r)
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  view : A.P₂.Sec →ₗ[ℂ] (X.G → (Induction.SmoothFunctions Q.P
    (twist Q.half.toMonoidHom (σ.comp Q.project))) ⊗[ℂ] V)
  faithful : Function.Injective view
  action : A.P₂.act.IntertwiningMap A.P₂.act
  induced : ∀ f x, view (action f) x =
    TensorProduct.map op.selfMap.toLinearMap LinearMap.id (view f x)

attribute [instance] Piece.grp Piece.top Piece.tg Piece.grpM Piece.topM
  Piece.addW Piece.modW Piece.addV Piece.modV

variable {A}

theorem Piece.trivial (p : A.Piece) (h : p.op.selfMap = 1) (f : A.P₂.Sec) :
    p.action f = f := by
  apply p.faithful
  funext x
  rw [p.induced, h]
  change TensorProduct.map (LinearMap.id (R := ℂ)) LinearMap.id (p.view f x) = _
  rw [TensorProduct.map_id]
  rfl

/-- The top in the two descriptions, by the normalized sorted operator
with its Levi identification and by the product in exponent order. -/
structure Decomposition (A : SortedModel X) where
  w : A.P.Lift
  op : ParabolicModel.Operator (external A.ρ A.Y.representation) w
  mid : A.Y.representation.IntertwiningMap A.Y.representation
  pieces : List A.Piece
  factor : ∀ f, op.selfMap f = pieces.foldr (fun p v => p.action v) (A.residualMap mid f)

namespace Decomposition
variable (T : A.Decomposition) (C : Column A.P₂ X.I) (paired : X.I.act.IntertwiningMap X.I.act)

def maps : StarMaps X :=
  ⟨A.P₂, A.into, A.leftInverse.injective, T.op.selfMap, C.vertical, paired⟩

def stages (h : ∀ p ∈ T.pieces, p.op.selfMap = 1) :
    StarMaps.TopStages.{u,g,r,i,o,r} (T.maps C paired) where
  U := A.U
  Y := A.Y
  ι := A.ι
  glOp := 1
  midOp := T.mid
  view := { toFun := fun f => f.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  faithful := fun _ _ e => Subtype.ext (Subtype.ext e)
  viewStd := { toFun := fun f => (A.standard f).1.1
               map_add' := by intros; rw [map_add]; rfl
               map_smul' := by intros; rw [map_smul]; rfl }
  viewInto := fun _ _ => rfl
  viewTop := by
    intro f x
    have hprod (l : List A.Piece) (hl : ∀ p ∈ l, p.op.selfMap = 1) (v : A.P₂.Sec) :
        l.foldr (fun p y => p.action y) v = v := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rw [List.foldr_cons, p.trivial (hl p (List.mem_cons_self ..))]
        exact ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    exact congrArg (fun v : A.P₂.Sec => v.1.1 x)
      ((T.factor f).trans (hprod T.pieces h _))

end Decomposition
end SortedModel
end Langlands.Endoscopy.CoTempered.MainDiagram
