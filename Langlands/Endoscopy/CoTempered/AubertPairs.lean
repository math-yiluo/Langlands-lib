import Langlands.Endoscopy.CoTempered.AubertComparisonStatement
import Langlands.Endoscopy.CoTempered.LocalHalving
import Langlands.Endoscopy.Classification.LocalSystem

/-! # The Aubert comparison on pairs of packet summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Langlands.Endoscopy.Packet

universe g r h u v w i o a

namespace AubertModel
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {W : Type r} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
  {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}

/-- The isomorphism on inductions carries the duals of the two restricted
inclusions to the inclusions of the corresponding restricted summands. -/
structure Matched (M : AubertModel.{g,r,h} ρ A σ R) (P : TwoSummands ρ) (Q : TwoSummands σ) where
  smooth : ∀ i, IsSmooth ((P.part i).toRepresentation.comp M.restrict)
  mem : ∀ i, M.Q (SmoothRep.of _ (smooth i))
  temperedSmooth : ∀ i, IsSmooth ((Q.part i).toRepresentation.comp M.restrict)
  temperedMem : ∀ i, M.Q (SmoothRep.of _ (temperedSmooth i))
  iso : ∀ i, M.D.obj (restrictObj M.Q M.restrict (Q.part i).toRepresentation
    (temperedSmooth i) (temperedMem i)) ≅
      restrictObj M.Q M.restrict (P.part i).toRepresentation (smooth i) (mem i)
  natural : ∀ i, M.D.map (restrictHom M.Q M.restrict (temperedSmooth i) (temperedMem i)
    M.temperedSmooth M.temperedMem (Q.incl i)) ≫ M.ι.hom = (iso i).hom ≫
      restrictHom M.Q M.restrict (smooth i) (mem i) M.smooth M.mem (P.incl i)

end AubertModel

/-- View an intertwiner on the original group through an identification of point groups. -/
def pullOperator {G H : Type g} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ H V}
    (e : G ≃ₜ* H) (A : σ.IntertwiningMap σ) :
    Representation.IntertwiningMap (σ.comp e.toMonoidHom) (σ.comp e.toMonoidHom) :=
  ⟨A.toLinearMap, fun x => A.isIntertwining' (e x)⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)

/-- The two subspaces on the tempered side are actual, distinct summands
of the induction for a single inducing occurrence. -/
def TemperedPair {y : Key K} (e : (B.group x).X ≃ₜ* (B.group y).X) (q : B.Presentation y)
    (d : (B.packet q.residual).Occ)
    (Q : TwoSummands ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)) : Prop :=
  q.t = 1 ∧ B.Paired y ∧ Function.Injective (B.packet y).pairing ∧
    ∃ (Nt : q.Counts) (St : R.Splitting q Nt)
      (indices : Bool → Nt.Summand ((B.packet q.residual).label d)),
      R.Realizes q Nt ∧ R.Acts q Nt ∧ indices false ≠ indices true ∧
      ∀ j, (Q.part j).toSubmodule = LinearMap.range
        ((St ((B.packet q.residual).toSupport d)).inc (indices j)).toLinearMap

/-- A realization of the two inclusions on each side of the swap. -/
def AubertPair (c : p.Class) (b b' : N.Summand c.val) : Prop :=
  ∃ P : TwoSummands (R.ind p c),
    (P.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
    (P.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap ∧
    ∃ (s : B.Swap x) (e : (B.group x).X ≃ₜ* (B.group s.original).X)
      (q : B.Presentation s.original) (d : (B.packet q.residual).Occ)
      (Q : TwoSummands ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)),
      TemperedPair R (x := x) (y := s.original) e q d Q ∧
      ∃ M : AubertModel.{_,_,h} (R.ind p c) (R.selfMap p p.flipAll c)
        ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)
        (pullOperator e (R.selfMap q q.flipAll ((B.packet q.residual).toSupport d))),
        Nonempty (M.Matched P Q) ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise)

/-- From naturality on summands to linear transport, and from the tempered
relation and the operator comparison to the pairwise comparison for halving. -/
def AubertPairsStatement : Prop :=
  (∀ {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {U : Type r} [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G U} {Rt : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ Rt) (P : TwoSummands ρ) (Q : TwoSummands σ),
      M.Matched P Q → Nonempty (AubertTransport Q P Rt M.B)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N), p.t = 1 →
    (∀ (c : p.Class) (b b' : N.Summand c.val), b ≠ b' →
      AubertPair.{g,r,h,u,v,w,i,o,a} R p N S c b b') → ComparesPairs R p N S

end Langlands.Endoscopy.CoTempered
