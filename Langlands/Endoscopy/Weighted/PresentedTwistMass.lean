import Langlands.Endoscopy.Weighted.TwistedActionPresentation
import Langlands.Endoscopy.Weighted.TruncatedTwistMass
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # Transfer of untruncated cell masses along an action presentation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Langlands.Ngo.Counting Langlands.Ngo.Nonstandard
open Langlands.GroupoidCardinality PointFibres
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 16000

namespace ActionPresentation
variable {P Y U M I : Type*} [Group P] [Group Y] [MulAction P U] [MulAction Y M]
    {μ : P →* Y} {f : U → M} (h : ActionPresentation μ f) (p : Weight (ActionCategory P U) I)

/-- Descend the label of a representative to the action it presents. -/
def transfer : Weight (ActionCategory Y M) I := p.pullback h.equivalence.inverse

theorem representative (y : M) : ∃ (x : U) (g : Y), g • f x = y ∧
    (h.transfer p).val (ActionCategory.objEquiv Y M y) = p.val (ActionCategory.objEquiv P U x) := by
  let z := ActionCategory.objEquiv Y M y
  let x := h.equivalence.inverse.obj z
  let a := (h.equivalence.counitIso.app z).hom
  exact ⟨x.back,a.hom,a.map_val,rfl⟩

/-- The descended fibre is equivalent to the original fibre. -/
def transferEquiv (i : I) : (fibre (h.transfer p) i).FullSubcategory ≌
    (fibre p i).FullSubcategory := by
  have : (fibre p i).IsClosedUnderIsomorphisms :=
    ⟨fun a hx => (p.invariant a.hom).symm.trans hx⟩
  exact h.equivalence.symm.congrFullSubcategory rfl

theorem transfer_mass (i : I) (hf : IsFinite (fibre p i).FullSubcategory) :
    stableCard (hf.of_equivalence (h.transferEquiv p i)) = stableCard hf :=
  weightedCard_pullback (h.transferEquiv p i) hf ⟨fun _ => (1 : ℂ), fun _ => rfl⟩

end ActionPresentation

namespace HeightBlock.ChamberCells
open _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology GMFamily DegreeFibre
open scoped Classical CategoryTheory.MonObj
universe u w t x
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} (A : B.ChamberCells R)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) {S : Type*} [AddCommGroup S]
  (i : B.C → S) (ξ : ↥(V ⊓ Lᗮ))
  {Y M : Type*} [Group Y] [MulAction Y M] {σ : Y ≃* Y} {τ : M ≃ M}
  (ha : ∀ g m, τ (g • m) = σ g • τ m)
  (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  (idx : TwistAverage.Classes k G ≃* Multiplicative S)
  {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  (a : SchemeAction G.toGrp Z)
  (inc : geometricPoints k G →* Y) (d : Y →* Multiplicative Γ)
  (j : RingPoint k Z (AlgebraicClosure k) → M) (t₀ : M → Γ)
  (hr : letI := geometricAction k G a
        Restriction inc d j t₀)
  (hj : ∀ x, j (pointFrobenius k Z x) = τ (j x))
  (hi : ∀ g, inc (geometricFrobeniusOnPoints k G.toGrp g) = σ (inc g))
  (ht : ∀ m, t₀ (τ m) = t₀ m)
  {P U : Type*} [Group P] [MulAction P U] {s : P ≃* P} {v : U ≃ U}
  (hb : ∀ g x, v (g • x) = s g • v x)
  {glue : P →* Y} {f : U → M} (h : ActionPresentation glue f)
  (hσ : ∀ g, glue (s g) = σ (glue g)) (hτ : ∀ x, f (v x) = τ (f x))
  (p : Weight (TwistedGroupoid s v hb) A.CellIndex)

/-- It suffices to know the fibre masses on the presenting groupoid, the cut
on translates of representatives, and the class of each local twist in a
Frobenius-invariant abelian quotient of the global acting group. -/
def presentedHitLabelling (b : ℂ) (q r : ℕ)
    (hc : ∀ (z : TwistedPoint s v hb) (g : Y), g • f z.point ∈ Set.range j ↔
      A.HitAdmissible L Q Γ ξ (A.cellAt hb p z) (t₀ (f z.point) + (d g).toAdd))
    {W : Type*} [CommGroup W] (κ : Y →* W) (hκ : ∀ g, κ (σ g) = κ g)
    (u₀ : S → W) (hu : Function.Injective u₀)
    (huinc : ∀ g, u₀ (idx (Langlands.GroupTheory.twistClass
      (geometricFrobeniusOnPoints k G.toGrp) g)).toAdd = κ (inc g))
    (hidx : ∀ z : TwistedPoint s v hb, κ (glue z.twist) = u₀ (-i (A.cellAt hb p z).1))
    (hf : ∀ z, IsFinite (fibre p z).FullSubcategory)
    (hm : ∀ z, (neutralOrder k G k : ℂ) * stableCard (hf z) = b * (q : ℂ)^r * A.mass z.1 z.2) :
    TwistAverage.HitLabelling k G idx a A L Q Γ i ξ b q r := by
  let := geometricAction k G a
  have H := h.twisted hb ha hσ hτ
  let p' := H.transfer p
  refine A.hitLabelling L Q Γ i ξ ha k G idx a inc d j t₀ hr hj hi ht p' b q r ?_ ?_
    (fun z => (hf z).of_equivalence (H.transferEquiv p z)) ?_
  · intro y
    obtain ⟨z,g,hg,hz⟩ := H.representative p y
    have hy : g • f z.point = y.point := congrArg TwistedPoint.point hg
    have hp : A.cellAt ha p' y = A.cellAt hb p z := hz
    rw [hp, ← hy, hr.height]
    exact hc z g
  · intro y g₀ hg₀
    obtain ⟨z,g,hg,hz⟩ := H.representative p y
    have hy : g * glue z.twist * (σ g)⁻¹ = y.twist := congrArg TwistedPoint.twist hg
    have hp : A.cellAt ha p' y = A.cellAt hb p z := hz
    apply hu
    rw [huinc, hg₀, ← hy, map_mul, map_mul, map_inv, hκ, hp, hidx]
    exact mul_inv_cancel_comm _ _
  · intro z
    rw [H.transfer_mass p z (hf z)]
    exact hm z

end HeightBlock.ChamberCells
end Langlands.Endoscopy.Weighted
