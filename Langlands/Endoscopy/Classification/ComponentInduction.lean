import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.Classification.MultiplicativeActionProof

/-! # Induced packets from a finite component action -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o t a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

/-- The representation for each supported residual class is split as a finite
sum of irreducible models. The action is allowed to depend on the occurrence
of that class. The original inclusions need not be eigenvectors. -/
structure ComponentAction (B : PacketTable.{u,v,w,i,g,r,o} K) (x y : Key K)
    (keep : (B.P y).I ↪ (B.P x).I)
    {V : (B.packet y).Support → Type t}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    (ρ : ∀ c, Representation ℂ (B.group x).X (V c)) where
  adm : ∀ c, IsAdmissible (ρ c)
  summand : B.S.Irr (B.P y).group → Type o
  [finite : ∀ c, Fintype (summand c)]
  label : ∀ c, summand c → B.S.Irr (B.P x).group
  splitting : ∀ c : (B.packet y).Support, Summands (ρ c) (fun b : summand c.val =>
    ((B.group x).model (label c.val b)).representation)
  act : ∀ j : (B.packet y).Occ, (B.P x).family.Full →
    let c := (B.packet y).toSupport j
    (ρ c).IntertwiningMap (ρ c)
  zero : ∀ j v, act j 0 v = v
  add : ∀ j a b v, act j (a + b) v = act j a (act j b v)
  residual : ∀ j s v, act j ((B.P x).family.centralRelations.mkQ (BlockProjection.pad keep s)) v =
    B.sign y j s • v

attribute [instance] ComponentAction.finite

namespace ComponentAction
variable {keep : (B.P y).I ↪ (B.P x).I} {V : (B.packet y).Support → Type t}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    {ρ : ∀ c, Representation ℂ (B.group x).X (V c)} (M : B.ComponentAction x y keep ρ)

abbrev Occ := Σ j : (B.packet y).Occ, M.summand ((B.packet y).label j)

/-- The normalized action trace at the Arthur shift of the test representative. -/
def value (s : A (B.P x).I) (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet y).Occ,
      let c := (B.packet y).toSupport j
      let T := M.act j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
      BaseChange.twistedDistribution (B.group x).haar (ρ c) (M.adm c) T.toLinearMap f

/-- Splittings of the same irreducible lists, adapted separately to each action. -/
structure Marking where
  character : M.Occ → AddChar (B.P x).family.Full ℂ
  split : ∀ j : (B.packet y).Occ,
    let c := (B.packet y).toSupport j
    Summands (ρ c) (fun b : M.summand c.val => ((B.group x).model (M.label c.val b)).representation)
  eigen : ∀ j b a z, M.act j a ((split j).inc b z) = character ⟨j,b⟩ a • (split j).inc b z

namespace Marking
variable {M} (d : M.Marking)

def packet : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := M.Occ
  label k := M.label _ k.2
  pairing := d.character

def Restricts : Prop := ∀ (k : M.Occ) s,
  d.character k ((B.P x).family.centralRelations.mkQ (BlockProjection.pad keep s)) =
    B.sign y k.1 s

end Marking
end ComponentAction

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) (p : B.Presentation x)

/-- Initial finite irreducible lists, before any identification with the target packet. -/
structure Lists where
  summand : B.S.Irr (B.P p.residual).group → Type o
  [finite : ∀ c, Fintype (summand c)]
  label : ∀ c, summand c → B.S.Irr (B.P x).group
  splitting : ∀ c : p.Class, Summands (R.ind p c) (fun b : summand c.val =>
    ((B.group x).model (label c.val b)).representation)

attribute [instance] Lists.finite

/-- Conditions on the normalized operators before extracting packet characters. -/
structure Descent : Prop where
  unit : ∀ c, R.NormalizedUnit p c
  translates : ∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes
  extension : ∀ c, R.ExtensionMultiplicative p c
  kernel : ∀ c n, p.componentHom n = 1 → R.pairedOp p c n = 1
  residual : ∀ (j : (B.packet p.residual).Occ) s v,
    R.pairedOp p ((B.packet p.residual).toSupport j)
      (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s))) v =
      B.sign p.residual j s • v

abbrev ActionAt := B.ComponentAction x p.residual p.keep (R.ind p)

def Models (M : R.ActionAt p) : Prop :=
  ∀ (j : (B.packet p.residual).Occ) (z : p.Word),
    M.act j ((B.P x).family.centralRelations.mkQ (p.component z)) =
      R.selfMap p z ((B.packet p.residual).toSupport j)

end Transfers.Operators
end PacketTable

/-- The action gives individual component characters and determines the resulting
packet by traces, including all joint multiplicities. -/
def ComponentInductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K} {keep : (B.P y).I ↪ (B.P x).I}
    {V : (B.packet y).Support → Type t}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    {ρ : ∀ c, Representation ℂ (B.group x).X (V c)} (M : B.ComponentAction x y keep ρ),
    Nonempty M.Marking ∧ ∀ d : M.Marking, d.Restricts ∧
      (∀ s f, B.S.distribution (B.P x) d.packet s f = M.value s f) ∧
      ∀ Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x),
        (∀ s f, M.value s f = B.S.distribution (B.P x) Q s f) ↔
          d.packet.Matches Q (Equiv.refl _) (AddEquiv.refl _)

/-- Specializations to any proper parabolic and to the presentations used for
the local intertwining relation, including the whole group. -/
def InductionByComponentsStatement : Prop :=
  ComponentInductionStatement.{u,v,w,i,g,r,o,t} ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K},
    (∀ (p : B.ProperInduction x) (L : B.GeneralLinear)
      (P : ParabolicModel (B.group x).X (p.Levi L))
      (M : B.ComponentAction x p.residual p.keep (p.ind L P)),
      ∃ d : p.Decomposition L P,
        (∀ s f, B.S.distribution (B.P x) d.packet s f = M.value s f) ∧
        (d.Assigned ↔ ∀ s f, M.value s f = B.S.distribution (B.P x) (B.packet x) s f)) ∧
    ∀ {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators),
      (∀ p : B.Presentation x, Function.Surjective p.componentHom ∧
        (R.Descent p → Nonempty (R.Lists p) → ∃ M : R.ActionAt p, R.Models p M)) ∧
      (D.ECR2 x → (∀ p : B.Presentation x, R.Descent p ∧ Nonempty (R.Lists p)) →
        (R.ALIR x ↔ ∀ (p : B.Presentation x) (z : p.Word) f,
          B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f =
            R.value p z f))

end Langlands.Endoscopy.Classification
