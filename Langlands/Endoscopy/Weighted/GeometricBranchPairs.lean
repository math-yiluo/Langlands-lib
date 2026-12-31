import Langlands.Endoscopy.Weighted.GeometricBranchTest
import Langlands.Endoscopy.Weighted.BranchSplitting

/-! # The action of the adelic centralizer in marked and unmarked coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Ngo.Hitchin.DiscProduct
universe u t w v r s'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  (S : ∀ i, LangSubgroup (G i)) (n : V → ℕ)

local notation "S₀" => (fun i => cycle (S i) (n i))
local notation "Q₀" => (Adeles S₀ ⧸ integral (geometricProduct S n))

namespace IndexedOrbits
variable {S} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))
  (H : ∀ i, (O i).orbits.GeometricTest)

local notation "O₀" => (fun i => IndexedOrbits.cycle (O i) (n i))
abbrev cycleFamily := family O₀
abbrev cycleFamilyTest := familyTest O₀ (fun i => cycleTest (O i) (n i) (H i))
local notation "R₀" => cycleFamily n O
local notation "T₀" => cycleFamilyTest n O H

abbrev IntegralCosets := {x : Q₀ // (R₀).geometricIntegral T₀ x}

abbrev IntegralAt (b : Branch n) := {z // (H b.1).keep z}

def atOrigin (b : Branch n) (z : IntegralAt n O H b) : Prop := z.val = QuotientGroup.mk 1

/-- The local component of translation by an adelic centralizer point. -/
def translateAt (a : (R₀).center) (b : Branch n) (z : IntegralAt n O H b) : IntegralAt n O H b :=
  ⟨(O b.1).orbits.embed (a b.1 b.2) • z.val, ((H b.1).stable _ _).mpr z.property⟩

def translateIntegral (a : (R₀).center) (x : IntegralCosets n O H) : IntegralCosets n O H :=
  ⟨(R₀).embed a • x.val, ((R₀).geometricIntegral_smul T₀ a x.val).mpr x.property⟩

theorem translateIntegral_apply (a : (R₀).center) (x : IntegralCosets n O H) (b : Branch n) :
    (integralBranchEquiv n O H (translateIntegral n O H a x)).val b =
      translateAt n O H a b ((integralBranchEquiv n O H x).val b) :=
  Subtype.ext (branchCoset_embed n O a x.val b)

variable {X : Type v} [TopologicalSpace X] {s : Finset X} {M : s → Type r}
  {L : X → Type s'} [∀ x, CommGroup (L x)]
  (D : BranchSplitting s (IntegralAt n O H) (atOrigin n O H) M L)

/-- Integral cosets read as marked data and away labels. -/
def pairEquiv : IntegralCosets n O H ≃ BranchSplitting.Pairs M L :=
  (integralBranchEquiv n O H).trans D.equiv

local notation "e₀" => pairEquiv n O H D
local notation "t₀" => translateAt n O H

theorem pairEquiv_translate (a : (R₀).center) (m : ∀ x : s, M x → M x) (p : awayClasses s L)
    (hm : ∀ x z, D.marked x (t₀ a _ z) = m x (D.marked x z))
    (hp : ∀ x h hx z, D.away x h hx (t₀ a _ z) = p.val x * D.away x h hx z)
    (x : IntegralCosets n O H) :
    e₀ (translateIntegral n O H a x) = (fun i => m i ((e₀ x).1 i), p * (e₀ x).2) := by
  apply Prod.ext
  · funext i
    exact (congrArg (D.marked i) (translateIntegral_apply n O H a x _)).trans (hm i _)
  · apply BranchSplitting.away_ext
    intro i h hi
    change (D.equiv (integralBranchEquiv n O H (translateIntegral n O H a x))).2.val i =
      p.val i * (D.equiv (integralBranchEquiv n O H x)).2.val i
    rw [D.equiv_away _ i h hi, D.equiv_away _ i h hi, translateIntegral_apply, hp]

variable {A : FrobeniusCentralizer (cycleFamily n O).center}
  (W : (geometricProduct S n).GeometricCut A (cycleFamily n O).embed)
  (c : BranchSplitting.Pairs M L → Prop)
  (hc : ∀ x, W.keep x ↔ ∃ h : (cycleFamily n O).geometricIntegral (cycleFamilyTest n O H) x,
    c (pairEquiv n O H D ⟨x,h⟩))

/-- Restriction to the cosets satisfying a cut read in the pair coordinates. -/
def cutPairEquiv : W.Point ≃ {y // c y} := by
  let e : W.Point ≃ {x : IntegralCosets n O H // c (e₀ x)} := {
    toFun x := ⟨⟨x.val, ((hc x.val).mp x.retained).choose⟩, ((hc x.val).mp x.retained).choose_spec⟩
    invFun y := ⟨y.val.val, (hc _).mpr ⟨y.val.property, y.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact e.trans ((e₀).subtypeEquiv fun _ => Iff.rfl)

theorem cutPairEquiv_translate (a : A.Principal) (m : ∀ x : s, M x → M x) (p : awayClasses s L)
    (hm : ∀ x z, D.marked x (t₀ a.val.val _ z) = m x (D.marked x z))
    (hp : ∀ x h hx z, D.away x h hx (t₀ a.val.val _ z) = p.val x * D.away x h hx z)
    (x : W.Point) :
    (cutPairEquiv n O H D W c hc (a • x)).val =
      (fun i => m i ((cutPairEquiv n O H D W c hc x).val.1 i),
        p * (cutPairEquiv n O H D W c hc x).val.2) :=
  pairEquiv_translate n O H D a.val.val m p hm hp ⟨x.val, ((hc x.val).mp x.retained).choose⟩

end IndexedOrbits
end Langlands.Endoscopy.Weighted.LangSubgroup
