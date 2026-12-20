import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.ECR.BlockSign

/-! # Aubert packets on a local table with fixed endoscopic choices -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Parameter.DualPairs
open scoped Classical

universe u v w i g r o a l

/-- Infinitesimal classes common to a parameter and its endoscopic factors.
Duality is ordinary or conjugate duality according to the coefficient field. -/
structure InfinitesimalData (C : ECR.Catalog.{u,v,w}) where
  Class : Type l
  dual : Class → Class
  invol : Function.Involutive dual
  classes : C.Block → Multiset Class
  twist : ∀ (η : C.U →* ℂˣ), C.character η → (∀ z, η (C.conjugate z) = (η z)⁻¹) →
    ∃ e : Class ≃ Class, (∀ c, dual (e c) = e (dual c)) ∧
      ∀ b, classes (C.twist η b) = (classes b).map e

def InfinitesimalData.beta {C : ECR.Catalog} (R : InfinitesimalData C) (M : Multiset C.Block) : ℂ :=
  (-1 : ℂ) ^ pairCount R.dual (M.bind R.classes)

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Representation data shared by all keys. The virtual character can depend on the
component of the test, while the dual and its sign depend only on the class. -/
structure Duality where
  dual : ∀ H, B.S.Irr H → B.S.Irr H
  injective : ∀ H, Function.Injective (dual H)
  sign : ∀ H, B.S.Irr H → ℂ
  virtual : ∀ P : ECR.Parameter.{u,v,w,i} B.C,
    A P.I → B.S.Irr P.group → B.S.Test P.group → ℂ

/-- A tempered source, a comparison of the two component presentations and
weight strings on the target presentation of the swapped parameter. -/
structure AubertRow (R : InfinitesimalData.{u,v,w,l} B.C) (x : Key K) where
  swap : B.Swap x
  weights : ∀ j, WeightString R.dual (B.C.arthurDim ((B.P x).block j))
  good : ∀ j, R.classes ((B.P x).block j) = (weights j).classes
  bad : ∀ b ∈ (B.P x).bad, R.classes (B.C.dualConj b) = (R.classes b).map R.dual

namespace AubertRow
variable {B} {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow R x) (J : B.Duality)

theorem iso (j k : (B.P x).I) (h : (B.P x).family.iso.r j k) :
    (X.weights j).classes = (X.weights k).classes := by
  rw [← X.good, ← X.good]
  exact congrArg R.classes h

/-- The output is constructed before imposing any character relation. -/
def packet : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) :=
  (B.P x).family.coTemperedPacket R.dual (fun j => (X.weights j).classes) X.iso
    X.swap.old (J.dual _)

/-- The table may number the new occurrences differently. -/
def Assigned : Prop := (X.packet J).Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

/-- The desired pairing on every representative, with the untwisted parts
of the swapped decomposition. -/
def Prescribed : Prop :=
  ∃ e : X.swap.old.Occ ≃ (B.packet x).Occ,
    (∀ j, (B.packet x).label (e j) = J.dual _ (X.swap.old.label j)) ∧
    ∀ j s, B.sign x (e j) s =
      R.beta (B.P x).blocks / (R.beta ((B.P x).plus s) * R.beta ((B.P x).minus s)) *
        X.swap.old.pairing j ((B.P x).family.centralRelations.mkQ s)

/-- Proposition 5.1.2 at the source occurrences, in the swapped coordinates. -/
def Star : Prop := ∀ j, X.swap.old.pairing j ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) =
  R.beta (B.P x).blocks * J.sign _ (X.swap.old.label j)

/-- Comparison of the virtual character on the indicated component. -/
def Virtual : Prop := ∀ s j f, B.S.Support (B.P x) s f →
  J.virtual (B.P x) s (X.swap.old.label j) f =
    J.sign _ (X.swap.old.label j) * B.S.theta _ (J.dual _ (X.swap.old.label j)) f

def data (hs : X.Star J) (hv : X.Virtual J) :
    ECR.AubertData.{u,v,w,i,g,max g (r+1),o,l} B.S (B.P x) where
  Class := R.Class
  D := R.dual
  invol := R.invol
  weights := X.weights
  iso := X.iso
  old := X.swap.old
  dual := J.dual _
  beta := R.beta (B.P x).blocks
  sign := J.sign _
  pairing := hs
  virtual := J.virtual (B.P x)
  character := hv

/-- The virtual sum uses the original pairing, without the shift by the Arthur element. -/
def sum (s : A (B.P x).I) (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ j, X.swap.old.pairing j ((B.P x).family.centralRelations.mkQ s) *
      J.virtual (B.P x) s (X.swap.old.label j) f

end AubertRow

/-- The same data are used at every co-tempered key through the standard degree `n`. -/
structure AubertFamily (n : ℕ) where
  R : InfinitesimalData.{u,v,w,l} B.C
  J : B.Duality
  source : ∀ x : Key K, x.G.degree ≤ n → x.G.CoTempered x.ψ → B.AubertRow R x

namespace AubertFamily
variable {B} {n : ℕ} (U : AubertFamily.{u,v,w,i,g,r,o,l} B n)

def Assigned : Prop := ∀ x h c, (U.source x h c).Assigned U.J

def Star : Prop := ∀ x h c, (U.source x h c).Star U.J

def Virtual : Prop := ∀ x h c, (U.source x h c).Virtual U.J

variable (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ)

/-- The virtual twisted GL distribution in the test coordinates of `D`. -/
abbrev Twisted := {f : (D.L x).Coset → ℂ // (D.L x).test f} → ℂ

/-- Transfer to the twisted GL virtual character. -/
def Principal (T : Twisted D x) : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t → T f = (U.source x h c).sum U.J 0 t.val

/-- Comparison with the actual extension and Haar measure of `D`. -/
def Normalized (T : Twisted D x) : Prop :=
  ∀ f, (D.L x).extendedTheta f = U.R.beta (B.P x).blocks * T f

/-- The two chosen twisted parameters must remain in the domain of the construction. -/
def Closed : Prop := ∀ s,
  let d := D.choice x s
  (d.pos.key.G.degree ≤ n ∧ d.pos.key.G.CoTempered d.pos.key.ψ) ∧
  (d.neg.key.G.degree ≤ n ∧ d.neg.key.G.CoTempered d.neg.key.ψ)

/-- Evaluate the virtual sum at the key of the factor, using its connected test. -/
def sideSum {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (a : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (t : B.S.ConnectedTest d.factor.param.group) : ℂ :=
  (U.source d.key a.1 a.2).sum U.J 0
    ((show d.factor.param.group = (B.P d.key).group from congrArg ECR.Parameter.group d.eq.symm) ▸ t.val)

/-- Ordinary or outer transfer on the allowed component, with the positive test first. -/
def Endoscopic (closed : Closed (n := n) D x) : Prop := ∀ s f, B.S.Support (B.P x) s f →
  ∀ t, (D.E x s).Matches f t → (U.source x h c).sum U.J s f =
    U.sideSum (D.choice x s).pos (closed s).1 t.1 *
    U.sideSum (D.choice x s).neg (closed s).2 t.2

end AubertFamily
end PacketTable
end Langlands.Endoscopy.Classification
