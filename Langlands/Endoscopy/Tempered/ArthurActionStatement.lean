import Langlands.Endoscopy.Tempered.ArthurCellStatement
import Langlands.Endoscopy.Tempered.OrderedActionStatement
import Langlands.Endoscopy.CoTempered.ArthurPacketOperators

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open GenericIntertwining ClassicalPinned InducedWhittaker FiniteLocal
open scoped Classical

universe u v k i g r o a j t q f h d b l z c₁ c₂ c₃ x₁ x₂ x₃ x₄

section Operators

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Ω : Type*} [Monoid Ω] {τ : Representation ℂ D.M V}
    {w : Ω → Lift D D} {κ : Ω → ℂ} {F : ∀ π : Representation ℂ D.M V, SameLeviFamily D.M π}

/-- The pinned factors of the reversed labels for the given Tits lift. -/
def arthurLambda (H : ArthurOperatorData.{g,r,d,b,l,_} τ w κ F) (a : Ω) : ℂˣ :=
  let A := H.lifts
  let := A.prime
  WeylInversions.lambda A.L
    (fun y => ((A.splitting.root A.μ (shape A.L y)).toRank A.e A.σ A.system A.μ).factor)
    (A.s a)

/-- Use the same Arthur section on a lift shifted on the left by a Levi element.
The equality of pullbacks is supplied by the shift. -/
def ArthurAt [MeasurableSpace G] [SecondCountableTopology G]
    (H : ArthurOperatorData.{g,r,d,b,l,_} τ w κ F) (a : Ω) (u : Lift D D)
    {m : ℕ} (σ : SignedPermutation m) (U : Subgroup G) (χ : U →* ℂˣ)
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  ∀ h : u.pullback = (w a).pullback,
    ArthurCell.{g,r,z} σ U χ u τ (h.symm ▸ H.line a) (arthurLambda H a) L

end Operators

set_option maxHeartbeats 3200000 in
/-- Ordinary action on the full cell and all selected connected families
with the unpaired regular entries of the given packet realization. -/
def ArthurActionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,k,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (S : P.SignedSource.{u,v,k,i,g,r,o,a,j,t,q,f,h})
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (e : Equiv.Perm (Fin P.p.t))
    (Z : ∀ c : P.p.Class, P.R.GenericRealization P.p c)
    (A : ∀ c, ArthurOperatorData.{g,r,d,b,l,0} ((Z c).model.rep (P.R.linear.inducing P.p c))
      (Z c).lift (Z c).scalar (Z c).family),
    S.ConnectedLines →
    Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) →
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) →
    (∀ c : P.p.Class,
      let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)
      Nontrivial L → ∃ w : Lift (Z c).model.D (Z c).model.D,
        w.rep = ((Z c).model.levi (1, S.ε) : (P.B.group P.x).X) * ((Z c).lift P.z.toWeyl).rep ∧
        ArthurAt.{g,r,d,b,l,z,0} (A c) P.z.toWeyl w (P.rootWord e) U χ L) →
    S.CommonCell U χ ∧ P.GenericActions.{u,v,k,i,g,r,o,a,c₁,c₂,c₃,x₁,x₂,x₃,x₄} U χ

end Langlands.Endoscopy.Tempered
