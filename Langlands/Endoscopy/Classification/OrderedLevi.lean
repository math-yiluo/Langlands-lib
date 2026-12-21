import Langlands.Endoscopy.Classification.LeviExpansion
import Langlands.Endoscopy.Classification.LeviSubdivision
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Orbital descent for induction from ordered endoscopic Levis -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical
universe u v w i g r o a

namespace LocalGroup

/-- Intersect the full Levi with the identity component in the packet group. -/
abbrev Cut.leviGroup {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H) : LocalGroup.{g} where
  X := C.M
  lc := C.lcM
  haar := C.dm
  isHaar := C.haarM
  identity := L.identity.comap (H.toSubgroup.subtype.comp C.M.subtype)
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The group acting by conjugation is the identity component, even for
orbital integrals on the other component. -/
@[instance_reducible] def conjugation (L : LocalGroup) : MulAction L.identity.toSubgroup L.X where
  smul h x := h.val * x * h.val⁻¹
  one_smul x := by change (1 : L.X) * x * 1⁻¹ = x; simp
  mul_smul h k x := by
    change (h.val * k.val) * x * (h.val * k.val)⁻¹ = h.val * (k.val * x * k.val⁻¹) * h.val⁻¹
    simp only [mul_inv_rev, mul_assoc]

abbrev ConjugacyRow (L : LocalGroup) :=
  letI := L.conjugation
  Tempered.OrbitRow (Cut.measure L L.identity) L.X

def orbital (L : LocalGroup) (R : L.ConjugacyRow) : Distribution L.X :=
  letI := L.conjugation
  R.value

/-- The common regular parameters index a transfer-factor sum on the full
space and a stable orbital integral on each of the ordered factors. -/
structure OrderedOrbits (L A B : LocalGroup.{g}) where
  Regular : Type g
  source : Regular → L.ConjugacyRow
  pos : Regular → A.ConjugacyRow
  neg : Regular → B.ConjugacyRow

namespace OrderedOrbits
variable {L A B : LocalGroup.{g}} (O : OrderedOrbits L A B)

def target (γ : O.Regular) : Distribution (A.X × B.X) :=
  Distribution.tensor (A.orbital (O.pos γ)) (B.orbital (O.neg γ))

def Matches (f : SchwartzBruhat L.X) (t : SchwartzBruhat (A.X × B.X)) : Prop :=
  ∀ γ, L.orbital (O.source γ) f = O.target γ t

def Stable (T : Distribution (A.X × B.X)) : Prop :=
  ∀ h k, (∀ γ, O.target γ h = O.target γ k) → T h = T k

end OrderedOrbits
end LocalGroup

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I)

/-- Parabolic charts for the component and the two connected factors,
with one Levi endoscopic datum per Weyl class. -/
structure OrderedCuts where
  P : Type
  Q : Type
  R : Type
  [fp : Fintype P]
  [fq : Fintype Q]
  [fr : Fintype R]
  ambient : LocalGroup.Cuts.{g,r} (B.group x) (B.acting x s) P
  pos : LocalGroup.Cuts.{g,r} (B.group (D.choice x s).pos.key) (B.acting (D.choice x s).pos.key 0) Q
  neg : LocalGroup.Cuts.{g,r} (B.group (D.choice x s).neg.key) (B.acting (D.choice x s).neg.key 0) R
  rows : LeviSubdivision.Rows.{0,0,0} P (Q × R)
  ambientRank : ∀ p, rows.ambient p = ambient.rank p
  endoscopicRank : ∀ j, rows.endoscopic j = pos.rank j.1 + neg.rank j.2
  groupOrbits : LocalGroup.OrderedOrbits (B.group x) (B.group (D.choice x s).pos.key)
    (B.group (D.choice x s).neg.key)
  leviOrbits : ∀ p (z : rows.Weyl p), LocalGroup.OrderedOrbits (ambient.cut p).leviGroup
    (pos.cut (rows.target p z).1).leviGroup (neg.cut (rows.target p z).2).leviGroup

attribute [instance] OrderedCuts.fp OrderedCuts.fq OrderedCuts.fr

namespace OrderedCuts
variable {D x s} (Y : OrderedCuts D x s)

abbrev left (t : (D.E x s).Tests) : SchwartzBruhat (B.group (D.choice x s).pos.key).X :=
  ((D.choice x s).pos.atKey rfl t.1).val

abbrev right (t : (D.E x s).Tests) : SchwartzBruhat (B.group (D.choice x s).neg.key).X :=
  ((D.choice x s).neg.atKey rfl t.2).val

abbrev pair (t : (D.E x s).Tests) := SchwartzBruhat.tensor (left t) (right t)

/-- Identify the packet table's notion of matching on the supported tests. -/
def Realizes : Prop :=
  ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t ↔ Y.groupOrbits.Matches f (pair t)

abbrev PairSpace (j : Y.Q × Y.R) := (Y.pos.cut j.1).M × (Y.neg.cut j.2).M

abbrev PairTest (j : Y.Q × Y.R) := SchwartzBruhat (Y.PairSpace j)

def constants (j : Y.Q × Y.R) (t : (D.E x s).Tests) : Y.PairTest j :=
  SchwartzBruhat.tensor ((Y.pos.cut j.1).constant (left t)) ((Y.neg.cut j.2).constant (right t))

/-- At a Levi parameter the two orbital sums on constant terms arise from
the same finite linear combination of ambient parameters. -/
def Descent : Prop :=
  ∀ p z (γ : (Y.leviOrbits p z).Regular), ∃ c : Y.groupOrbits.Regular →₀ ℂ,
    (∀ f, B.S.Support (B.P x) s f →
      (Y.ambient.cut p).leviGroup.orbital ((Y.leviOrbits p z).source γ)
          ((Y.ambient.cut p).constant f) =
        c.sum fun δ a => a * (B.group x).orbital (Y.groupOrbits.source δ) f) ∧
    (∀ t, (Y.leviOrbits p z).target γ (Y.constants (Y.rows.target p z) t) =
        c.sum fun δ a => a * Y.groupOrbits.target δ (pair t))

/-- Support on the corresponding component of the ambient Levi. -/
def Supported (p : Y.P) (h : SchwartzBruhat (Y.ambient.cut p).M) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    (s ∈ (B.P x).family.plus → ∀ m, m ∉ (Y.ambient.cut p).leviGroup.identity → h m = 0) ∧
    (s ∉ (B.P x).family.plus → ∀ m, m ∈ (Y.ambient.cut p).leviGroup.identity → h m = 0)

def PreservesSupport : Prop :=
  ∀ p f, B.S.Support (B.P x) s f → Y.Supported p ((Y.ambient.cut p).constant f)

/-- Transfer of a distribution on the product of the endoscopic Levis. -/
def IsTransfer (p : Y.P) (z : Y.rows.Weyl p) (T : Distribution (Y.PairSpace (Y.rows.target p z)))
    (U : Distribution (Y.ambient.cut p).M) : Prop :=
  ∀ h, Y.Supported p h → ∀ k, (Y.leviOrbits p z).Matches h k → U h = T k

/-- Induction by transposition of normalized constant terms, on one Weyl class. -/
def Induction : Prop :=
  ∀ p z T U, Y.IsTransfer p z T U →
    ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
      U ((Y.ambient.cut p).constant f) = T (Y.constants (Y.rows.target p z) t)

end OrderedCuts

/-- The geometric descent criterion implies the single-Levi induction comparison. -/
def OrderedInductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s),
    Y.Realizes → Y.PreservesSupport → Y.Descent → Y.Induction

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
