import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Representation.Induction.Equivalences

/-! # The one-block Levi and its induced operators -/

noncomputable section
namespace Langlands.Endoscopy.Classification

universe u v w i g r s o a

namespace ParabolicModel
variable {G M N : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (P : ParabolicModel G M) (e : M ≃ₜ* N)

/-- Change only the coordinates on the Levi, keeping the subgroup and its half modulus. -/
def reindex : ParabolicModel G N where
  P := P.P
  closed := P.closed
  project := e.toMonoidHom.comp P.project
  lift := P.lift.comp e.symm.toMonoidHom
  section_eq m := by
    change e (P.project (P.lift (e.symm m))) = m
    rw [P.section_eq, e.apply_symm_apply]
  contProject := e.continuous.comp P.contProject
  contLift := P.contLift.comp e.symm.continuous
  half := P.half

variable {P}

def Lift.reindex (w : P.Lift) : (P.reindex e).Lift where
  rep := w.rep
  act := (e.symm.trans w.act).trans e
  acts m := by
    change (P.lift (e.symm (e (w.act (e.symm m)))) : G) =
      w.rep * P.lift (e.symm m) * w.rep⁻¹
    rw [e.symm_apply_apply, w.acts]

variable {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type s} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ M V} (σ : Representation ℂ N U)
    (T : π.Equiv (σ.comp e.toMonoidHom))

/-- Transport a section by postcomposing its values, with no change to its argument. -/
def indReindex (P : ParabolicModel G M) : (P.ind π).Equiv ((P.reindex e).ind σ) :=
  Induction.smoothInducedEquiv P.P (twistEquiv P.half.toMonoidHom
    (Representation.Equiv.mk T.toLinearEquiv (fun m => T.isIntertwining' (P.project m))))

/-- The same change of basis on the Weyl translate. -/
def translated (w : P.Lift) : Representation.Equiv (π.comp w.act.symm.toMonoidHom)
    ((σ.comp (w.reindex e).act.symm.toMonoidHom).comp e.toMonoidHom) :=
  Representation.Equiv.mk T.toLinearEquiv (fun m => by
    change T.toLinearEquiv.toLinearMap.comp (π (w.act.symm m)) =
      (σ (e (w.act.symm (e.symm (e m))))).comp T.toLinearEquiv.toLinearMap
    rw [e.symm_apply_apply]
    exact T.isIntertwining' _)

/-- Conjugate the normalized map and transport the paired extension separately. -/
def Operator.reindex {w : P.Lift} (A : Operator π w) : Operator σ (w.reindex e) where
  normalized :=
    (indReindex e _ (translated e σ T w) P).toIntertwiningMap.comp
      (A.normalized.comp (indReindex e σ T P).symm.toIntertwiningMap)
  extension := Representation.Equiv.mk
    ((T.toLinearEquiv.symm.trans A.extension.toLinearEquiv).trans T.toLinearEquiv)
    (fun n => by
      obtain ⟨m, rfl⟩ := e.surjective n
      exact (((translated e σ T w).symm.trans A.extension).trans T).isIntertwining' m)

end ParabolicModel

namespace OneBlock
open scoped TensorProduct

variable {ι : Type} [Unique ι] {H : ι → Type g} [∀ j, Group (H j)]
    [∀ j, TopologicalSpace (H j)] {L : Type g} [Group L] [TopologicalSpace L]
    {V : ι → Type r} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {U : Type r} [AddCommGroup U] [Module ℂ U]

/-- Evaluate the GL coordinate and retain the residual coordinate. -/
def evalLevi (H : ι → Type g) [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
    (L : Type g) [Group L] [TopologicalSpace L] : ((∀ j, H j) × L) ≃ₜ* (H default × L) where
  toMulEquiv := (MulEquiv.piUnique H).prodCongr (MulEquiv.refl L)
  continuous_toFun := ((continuous_apply default).comp continuous_fst).prodMk continuous_snd
  continuous_invFun := ((Homeomorph.piUnique H).symm.continuous.comp continuous_fst).prodMk
    continuous_snd

/-- Evaluate the tensor of GL vectors in the unique factor. -/
def evalTensor (τ : ∀ j, Representation ℂ (H j) (V j)) (σ : Representation ℂ L U) :
    Representation.Equiv (Induction.BinaryTensor.external (FiniteTensor.external τ) σ)
      ((Induction.BinaryTensor.external (τ default) σ).comp (evalLevi H L).toMonoidHom) := by
  let T := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := V) (default : ι)
  have h (m : ∀ j, H j) (v : PiTensorProduct ℂ V) :
      T (FiniteTensor.external τ m v) = τ default (m default) (T v) := by
    have hm : T.toLinearMap.comp (FiniteTensor.external τ m) =
        (τ default (m default)).comp T.toLinearMap := by
      ext f
      simp only [T, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, FiniteTensor.external_tprod,
        PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact DFunLike.congr_fun hm v
  refine Representation.Equiv.mk (TensorProduct.congr T (LinearEquiv.refl ℂ U)) ?_
  intro m
  apply TensorProduct.ext'
  intro v u
  change T (FiniteTensor.external τ m.1 v) ⊗ₜ[ℂ] σ m.2 u =
    τ default (m.1 default) (T v) ⊗ₜ[ℂ] σ m.2 u
  rw [h]

end OneBlock

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

abbrev blockGroup (j : Fin p.t) := R.linear.group (B.C.dim (p.gl j))

abbrev blockRep (j : Fin p.t) (c : p.Class) := Induction.BinaryTensor.external
  ((R.blockGroup p j).model (R.linear.rep (p.gl j))).representation
  ((B.group p.residual).model c.val).representation

private abbrev uniqueBlock (h : p.t = 1) (j : Fin p.t) : Unique (Fin p.t) where
  default := j
  uniq k := Fin.ext (by omega)

def blockLevi (h : p.t = 1) (j : Fin p.t) :
    R.linear.Levi p ≃ₜ* ((R.blockGroup p j).X × (B.group p.residual).X) :=
  letI := uniqueBlock p h j
  OneBlock.evalLevi (fun k : Fin p.t => (R.blockGroup p k).X) (B.group p.residual).X

def blockTensor (h : p.t = 1) (j : Fin p.t) (c : p.Class) :
    Representation.Equiv (R.linear.inducing p c)
      ((R.blockRep p j c).comp (R.blockLevi p h j).toMonoidHom) :=
  letI := uniqueBlock p h j
  OneBlock.evalTensor (fun k : Fin p.t =>
    ((R.blockGroup p k).model (R.linear.rep (p.gl k))).representation)
    ((B.group p.residual).model c.val).representation

variable (h : p.t = 1) (j : Fin p.t)

abbrev blockModel := (R.model p).reindex (R.blockLevi p h j)

abbrev blockInd (c : p.Class) := ParabolicModel.indReindex (R.blockLevi p h j)
  (R.blockRep p j c) (R.blockTensor p h j c) (R.model p)

abbrev blockOp (z : p.Word) (c : p.Class) := (R.op p z c).reindex (R.blockLevi p h j)
  (R.blockRep p j c) (R.blockTensor p h j c)

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification

universe u v w i g r o a

/-- On a one-block presentation the map obtained by evaluating the GL tensor
intertwines the full self-maps, and it separately identifies both factors. -/
def OneBlockStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (h : p.t = 1) (j : Fin p.t)
    (z : p.Word) (c : p.Class),
    let A := R.blockOp p h j z c
    let F := R.blockInd p h j c
    let T := R.blockTensor p h j c
    (∀ f g, (A.normalized (F f)).1.1 g = T ((R.normalized p z.toWeyl c f).1.1 g)) ∧
    (∀ v, A.extension (T v) = T ((R.op p z c).extension v)) ∧
    (∀ f, A.selfMap (F f) = F (R.selfMap p z c f))

end Langlands.Endoscopy.CoTempered
