import Langlands.Endoscopy.Weighted.ReferenceDualLifts
import Langlands.Endoscopy.Weighted.DiagramSectionChamber
import Langlands.Endoscopy.LocalDuality.PinnedCentre

/-! # Lattice evaluations of the two pinned sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted.AbsoluteWord
open GroupScheme Nonstandard LocalDuality TransferFactor TransferFactor.Splitting Parameter
open DiagramRootSymmetry
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {Λ J J' : Type} [Group Λ] [Group J] [Group J'] [MulDistribMulAction Λ J]
  [MulDistribMulAction Λ J'] {n : Λ → J} {D : BasedDatum.{0,0,0}} {V : Type} [AddCommGroup V]

/-- The full lattice evaluation at minus one, with the absolute Weyl lifts
and the action of the twisted root datum. The lattice may be either the
cocharacter lattice or the character lattice. -/
structure LatticeSection (D : BasedDatum.{0,0,0}) (u : AbsoluteWord D.I n)
    (r : Λ →* D.datum.Aut) (v : D.I → V) where
  sign : V →+ Additive u.U
  law : u.Law (fun i => (sign (v i)).toMul)
  positive : ∀ i, i ∈ u.o.pos ↔ D.base.IsPos i
  action : ∀ g i, u.o.act (u.pull g) i = (r g).indexEquiv i
  lift : ∀ w : D.datum.weylGroup, ∃ l, ∀ i, u.o.act l i = w.val.indexEquiv i

section Transport
variable {I : Type} (u : AbsoluteWord I n) (m : J →* J') (hm : ∀ (g : Λ) x, m (g • x) = g • m x)

/-- View the same normalizers in a common ambient group. -/
def push : AbsoluteWord I (fun g => m (n g)) where
  L := u.L
  G := u.G
  U := u.U
  o := u.o
  j := u.j
  word := u.word
  pull := u.pull
  m := m.comp u.m
  equiv g x := (congrArg m (u.equiv g x)).trans (hm g _)
  agrees g := congrArg m (u.agrees g)

theorem push_length [Fintype I] (h : u.InversionLength) : (u.push m hm).InversionLength := h

end Transport

namespace LatticeSection
variable {u : AbsoluteWord D.I n} {r : Λ →* D.datum.Aut} {v : D.I → V}
  (s : LatticeSection D u r v)

def weyl : WeylAction D u := ⟨D.base,s.positive,s.lift⟩

def push (m : J →* J') (hm : ∀ (g : Λ) x, m (g • x) = g • m x) : LatticeSection D (u.push m hm) r v :=
  ⟨s.sign,s.law,s.positive,s.action,s.lift⟩

include s

theorem root (g : Λ) (i : D.I) (y : D.Y) :
    D.datum.root' (u.o.act (u.pull g) i) y = D.datum.root' i ((r g).coweightEquiv y) := by
  rw [s.action]
  have h := (r g).root'_coweightEquiv i ((r g).coweightEquiv y)
  rwa [LinearEquiv.symm_apply_apply] at h

/-- Strict positivity on the simple roots determines all root signs. -/
theorem positive_iff (y : D.Y) (hy : ∀ i ∈ D.base.support, 0 < D.datum.root' i y) (i : D.I) :
    i ∈ u.o.pos ↔ 0 < D.datum.root' i y := by
  let f := D.datum.flip.toLinearMap y
  have h (x : D.X) (hx : x ∈ AddSubmonoid.closure (D.datum.root '' (D.base.support : Set D.I))) :
      x = 0 ∨ 0 < f x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨j,hj,rfl⟩ := hx; exact .inr (hy j hj)
    | zero => exact .inl rfl
    | add x z _ _ h₁ h₂ =>
      rcases h₁ with rfl|h₁
      · rwa [zero_add]
      rcases h₂ with rfl|h₂
      · rw [add_zero]; exact .inr h₁
      exact .inr (by rw [map_add]; exact add_pos h₁ h₂)
  rw [s.positive]
  constructor
  · intro hi
    exact (h _ ((LinearAlgebra.RootDatumZeroFace.isPos_iff_mem_closure D.base i).mp hi)).resolve_left
      (D.datum.ne_zero i)
  · intro hi
    by_contra hn
    have hn' := (h _ ((LinearAlgebra.RootDatumZeroFace.neg_mem_closure_iff_not_isPos D.base i).mpr hn)).resolve_left
      (neg_ne_zero.mpr (D.datum.ne_zero i))
    rw [map_neg] at hn'
    exact (neg_pos.mp hn').not_gt hi
end LatticeSection

namespace TitsAction
section Geometry
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F K G) (hd : IsRationalSplitting d)
  (r : Λ →* d.toSplitPinning.rootDatum.Aut) (c : Λ →* Gal(K/F))
  (h : ∀ g, r g * (d.galoisAction (c g))⁻¹ ∈ d.toSplitPinning.rootDatum.weylGroup)
private local instance : d.toSplitPinning.rootDatum.IsReduced := d.toSplitPinning.isReduced

/-- The geometric sign is evaluation of a cocharacter at minus one. -/
def geometricLattice : let := MulDistribMulAction.compHom (G.affinePoints (CommAlgCat.of F K)) c
    LatticeSection (pinningDatum d) (absolute d hd r c h) r d.toSplitPinning.rootDatum.coroot := by
  let := MulDistribMulAction.compHom (G.affinePoints (CommAlgCat.of F K)) c
  let z := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm (-1)
  exact { sign := evalPoint (H := d.toSplitPinning.torus) z
          law := absolute_law d hd r c h
          positive := fun _ => Iff.rfl
          action := fun _ _ => rfl
          lift := fun w => ⟨embedWeyl d.toSplitPinning.base d.galoisAction w,fun _ => rfl⟩ }
end Geometry

namespace Dual
open TransferFactor.DualTits
variable {W : Type} [Group W] {k : ℕ} {grp : Subgroup (ComplexGL k × W)}
  [Fintype D.I] {Γ : Type} [Group Γ] {ρ : Representation ℤ Γ D.Y} {δ : Γ →* D.datum.Aut}
  {q : W →* Γ} {j : (Multiplicative D.Y →* ℂˣ) →* ComplexGL k}
  {x : D.I → Multiplicative ℂ →* ComplexGL k} {s : W → ComplexGL k}
  (H : TwistData grp D.datum D.base ρ δ q j x s)

def characterSign (D : BasedDatum.{0,0,0}) : D.X →+ Additive (Multiplicative D.Y →* ℂˣ) :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (tensorPoint D.datum.toLinearMap (-1) a)) fun a b => by
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro y
    change tensorPoint _ _ (a + b) y = tensorPoint _ _ a y * tensorPoint _ _ b y
    simp only [tensorPoint_apply,map_add,LinearMap.add_apply,zpow_add]

/-- The dual sign is the point given by the original character at minus one. -/
def dualLattice : let := action H
    LatticeSection D (absolute H) (δ.comp q) D.datum.root := by
  let := action H
  exact { sign := characterSign D
          law := absolute_law H
          positive := fun _ => Iff.rfl
          action := fun _ _ => rfl
          lift := fun w => ⟨embedWeyl D.base (star H) w,fun _ => rfl⟩ }
end Dual
end TitsAction
end Langlands.Endoscopy.Weighted.AbsoluteWord
