import Langlands.Endoscopy.CoTempered.RationalCenterMate
import Langlands.Endoscopy.CoTempered.RationalRankConcentration
import Langlands.Endoscopy.CoTempered.ComponentTerminalRetract
import Langlands.Endoscopy.CoTempered.ComponentSingle

/-! # The common comparison on operators and the assigned summands -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory MeasureTheory
universe u v j r

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted ComponentEuler

section
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G V} {ρ : Representation ℂ H W}
    {Y : Type j} [Fintype Y] {U U' : Y → Type r} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] [∀ i, AddCommGroup (U' i)] [∀ i, Module ℂ (U' i)]
    {τ : ∀ i, Representation ℂ G (U i)} {π : ∀ i, Representation ℂ H (U' i)}
    {S : Summands σ τ}

/-- Apply the splitting functor on the total source and transport to the actual target. -/
def DualImages.mapTotal (P : DualImages S ρ π) (f : σ.IntertwiningMap σ) :
    ρ.IntertwiningMap ρ :=
  let A : P.Q.FullSubcategory := ⟨SmoothRep.of σ P.smooth, P.mem⟩
  let g : A ⟶ A := ObjectProperty.homMk (SmoothRep.ofHom f)
  P.total.toIntertwiningMap.comp ((SmoothRep.hom (P.F.map g)).comp P.total.symm.toIntertwiningMap)

end

namespace RationalRealization
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    {t : ℕ} (Z : CenterRanks) (M : L.AubertModels.{u,max (u+1) v})
    (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]

local notation "d" => Fintype.card E.chart.Roots - t
local notation "χ" => Z.correction D

/-- Convert the character data of one label to the prescribed equivalence
for the Levi or ambient terminal object. -/
def Matches.centerLabel (m : E.Matches C.family) (π : L.Irr.{u,max (u+1) v})
    (h : E.restrictionRank.{u,v} t (L.model π))
    (rank : M.rank π = d + Z.total)
    (inner : InnerTerms C M π d Z ν (m.exactTerminal_of_rank h))
    (outer : StableTerms C M π d Z ν (m.exactTerminal_of_rank h))
    (compute : M.Computes π) :
    ((C.fullFunctor.{u,u,max (u+1) v} d).obj (L.model π)).representation.Equiv
      (twist χ (M.sharp π).representation) :=
  Classical.choice ((assigned_label.{u,max (u+1) v,u} C M π d Z ν
    ⟨m.exactTerminal_of_rank h, rank, inner, outer, compute⟩).assigned (Z.trivial_on D))

namespace FullComparison
variable {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.FullComparison.{u,v} C t (SmoothRep.pullback b (SmoothRep.of σ hs))
      (SmoothRep.twist (Z.correction D) (Z.correction_open D) X))
    (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (rank : ∀ i, M.rank (a i) = Fintype.card E.chart.Roots - t + Z.total)
    (inner : ∀ i, InnerTerms.{u,max (u+1) v,u} C M (a i) (Fintype.card E.chart.Roots - t) Z ν
      ((J.matchesFamily.exactTerminal_of_rank J.rank).summand S i _ (src i)))
    (outer : ∀ i, StableTerms.{u,max (u+1) v,u} C M (a i) (Fintype.card E.chart.Roots - t) Z ν
      ((J.matchesFamily.exactTerminal_of_rank J.rank).summand S i _ (src i)))
    (compute : ∀ i, M.Computes (a i))

local notation "N" => J.untwisted (Z.correction D) (Z.trivial_on D)

/-- Map the actual inclusion ranges using the center correction on every
summand. The comparison supplies exactness in the required degree. -/
def centerImages : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b (C.fullFunctor.{u,u,max (u+1) v} d) hs X.representation
    a c (fun i => L.model (a i)) src label χ (Z.correction_open D)
    (fun i => Classical.choice ((assigned_label.{u,max (u+1) v,u} C M (a i) d Z ν
      ⟨(J.matchesFamily.exactTerminal_of_rank J.rank).summand S i _ (src i), rank i,
        inner i, outer i, compute i⟩).assigned (Z.trivial_on D))) (N).total

local notation "P" => J.centerImages Z M ν S b hs a c src label rank inner outer compute

/-- Applying the functor of `DualImages` to any full endomorphism gives
the full transport used for the connected operator. -/
theorem centerImages_mapTotal (f : σ.IntertwiningMap σ) :
    (P).mapTotal f = (N).transport (N)
      ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩ := by
  ext x
  rfl

variable {T : Type u} [Group T] [TopologicalSpace T]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ T)}
    (I : Q.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom))
    (hR : Function.Bijective R)

theorem center_fullEndomorphisms :
    (J.untwistedModel χ (Z.trivial_on D) I B R hR).FullEndomorphisms :=
  J.untwistedModel_fullEndomorphisms χ (Z.trivial_on D) I B R hR

theorem centerImages_total (x : (C.fullFunctor.{u,u,max (u+1) v} d).obj
    (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (P).total x = (J.untwistedTerminal χ (Z.trivial_on D) I B R hR).comparison x :=
  ((N).asTerminal_apply I B R hR (J.untwisted_natural χ (Z.trivial_on D) J) x).symm

end FullComparison
end RationalRealization
end Langlands.Endoscopy.CoTempered
