import Langlands.Endoscopy.Weighted.RepresentativeHits

/-! # Chamber hits for a presentation by the full degree group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting Langlands.Ngo.Nonstandard
open Langlands.GroupoidCardinality GMFamily DegreeFibre
open scoped Classical CategoryTheory.MonObj
universe u w x t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 18000

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} (A : B.ChamberCells R)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) (ξ : ↥(V ⊓ Lᗮ))
  {Λ : Type*} (ρ : Γ → Λ) (hρ : Function.Injective ρ)

/-- A full degree is allowed precisely when it comes from a row hit. -/
def FullHit (c : A.CellIndex) (l : Λ) : Prop :=
  ∃ g : Γ, ρ g = l ∧ A.HitAdmissible L Q Γ ξ c g

/-- Recover the unique row height and retain the cell. -/
def rowHits : {z : A.CellIndex × Λ // A.FullHit L Q Γ ξ ρ z.1 z.2} ≃
    {z : A.CellIndex × Γ // A.HitAdmissible L Q Γ ξ z.1 z.2} where
  toFun z := ⟨(z.val.1, z.property.choose), z.property.choose_spec.2⟩
  invFun z := ⟨(z.val.1, ρ z.val.2), z.val.2, rfl, z.property⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.choose_spec.1)
  right_inv z := by
    let h : A.FullHit L Q Γ ξ ρ z.val.1 (ρ z.val.2) := ⟨z.val.2,rfl,z.property⟩
    exact Subtype.ext (Prod.ext rfl (hρ h.choose_spec.1))

namespace TwistedOrbits
variable {A} {m : ℂ} (T : A.TwistedOrbits m)
  {Y M : Type*} [Group Y] [MulAction Y M] {σ : Y ≃* Y} {τ : M ≃ M}
  (ha : ∀ g z, τ (g • z) = σ g • τ z)
  (glue : T.P →* Y) (f : T.M → M) (H : ActionPresentation glue f)
  (hσ : ∀ g, glue (T.σ g) = σ (glue g)) (hτ : ∀ z, f (T.τ z) = τ (f z))

/-- The descended label can be witnessed by the specified representative,
with one translating element for both the point and the twisting element. -/
theorem translate_rep (z : TwistedPoint σ τ ha) :
    let h := H.twisted T.compatible ha hσ hτ
    let c := A.cellAt ha (h.transfer T.orbits.label) z
    ∃ g : Y, g • f (T.orbits.rep c).back.point = z.point ∧
      g * glue (T.twist c.1) * (σ g)⁻¹ = z.twist := by
  intro h c
  obtain ⟨x,g,hg,hc⟩ := h.representative T.orbits.label z
  obtain ⟨a⟩ := T.orbits.arrow (ActionCategory.objEquiv T.P _ x)
  let p : T.P := a.hom
  have hp : p • x = (T.orbits.rep c).back := by
    unfold c cellAt
    rw [hc]
    exact a.map_val
  have ht : (g * (glue p)⁻¹) • H.project T.compatible ha hτ (T.orbits.rep c).back = z := by
    rw [← hp, H.project_smul T.compatible ha hσ hτ, mul_smul, inv_smul_smul, hg]
  refine ⟨_, congrArg TwistedPoint.point ht, ?_⟩
  rw [← T.index c]
  exact congrArg TwistedPoint.twist ht

variable [AddCommGroup Λ] {S : Type*} [AddCommGroup S]
  {W : Type*} [CommGroup W] (κ : Y →* W) (hκ : ∀ g, κ (σ g) = κ g)
  (u₀ : S → W) (hu : Function.Injective u₀)
  (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  (idx : TwistAverage.Classes k G ≃* Multiplicative S)
  {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  (a : SchemeAction G.toGrp Z)
  (inc : geometricPoints k G →* Y) (d : Y →* Multiplicative Λ)
  (j : RingPoint k Z (AlgebraicClosure k) → M) (t₀ : M → Λ)
  (hr : letI := geometricAction k G a
        Restriction inc d j t₀)
  (hj : ∀ x, j (pointFrobenius k Z x) = τ (j x))
  (hi : ∀ g, inc (geometricFrobeniusOnPoints k G.toGrp g) = σ (inc g))
  (ht : ∀ x, t₀ (τ x) = t₀ x)
  (huinc : ∀ g, u₀ (idx (Langlands.GroupTheory.twistClass
    (geometricFrobeniusOnPoints k G.toGrp) g)).toAdd = κ (inc g))

private theorem weight_ext {C I : Type*} [Category C] {v w : Weight C I}
    (h : ∀ x, v.val x = w.val x) : v = w := by
  cases v
  cases w
  congr
  exact funext h

/-- Use full degrees on the untruncated action and the smaller row lattice
on the chamber hits. The two groups of acting points are unchanged. -/
def fullHits (b : ℂ) (q r : ℕ) (hn : (neutralOrder k G k : ℂ) = b * (q : ℂ)^r * m)
    (hc : ∀ (c : A.CellIndex) (g : Y), g • f (T.orbits.rep c).back.point ∈ Set.range j ↔
      A.FullHit L Q Γ ξ ρ c (t₀ (g • f (T.orbits.rep c).back.point))) :
    TwistAverage.HitLabelling k G idx a A L Q Γ (T.classIndex glue κ u₀) ξ b q r := by
  let := geometricAction k G a
  let h := hr.twisted ha (geometricAction_frobenius k G a) hj hi
  let H' := H.twisted T.compatible ha hσ hτ
  let p := H'.transfer T.orbits.label
  let R₀ := A.FullHit L Q Γ ξ ρ
  let e := (A.rowHits L Q Γ ξ ρ hρ).trans (A.hitEquiv L Q Γ (T.classIndex glue κ u₀) ξ)
  have cut : ∀ z, z ∈ Set.range (hr.extend ha (geometricAction_frobenius k G a) hj) ↔
      R₀ (A.cellAt ha p z) (t₀ z.point) := by
    intro z
    obtain ⟨g,hg,_⟩ := T.translate_rep ha glue f H hσ hτ z
    rw [hr.mem_extend ha (geometricAction_frobenius k G a) hj ht, ← hg]
    exact hc _ g
  refine ⟨h.levels p R₀ cut e, ?_, ?_⟩
  · apply weight_ext
    intro x
    let z := hr.extend ha (geometricAction_frobenius k G a) hj x.back
    let c := A.cellAt ha p z
    obtain ⟨g,_,hg⟩ := T.translate_rep ha glue f H hσ hτ z
    have hw : u₀ (idx (Langlands.GroupTheory.twistClass
        (geometricFrobeniusOnPoints k G.toGrp) x.back.twist)).toAdd = κ (glue (T.twist c.1)) := by
      rw [huinc]
      change κ z.twist = _
      rw [← hg, map_mul, map_mul, map_inv, hκ, mul_inv_cancel_comm]
    change -T.classIndex glue κ u₀ c.1 = (idx (Langlands.GroupTheory.twistClass
      (geometricFrobeniusOnPoints k G.toGrp) x.back.twist)).toAdd
    rw [classIndex, neg_neg, ← hw, Function.leftInverse_invFun hu]
  · obtain ⟨hf,hm⟩ := T.orbits.normalized _ _ _ _ hn
    suffices ∀ z : Σ l, A.Index L Q Γ (T.classIndex glue κ u₀) ξ l,
        TwistAverage.labelledMass k G a (h.levels p R₀ cut e) z =
          b * (q : ℂ)^r * A.mass z.2.1.val z.2.2.1 from fun l z => this ⟨l,z⟩
    intro z
    obtain ⟨u,rfl⟩ := e.surjective z
    have hf' := (hf u.val.1).of_equivalence (H'.transferEquiv T.orbits.label u.val.1)
    rw [TwistAverage.labelledMass, h.level_mass p R₀ cut e u _ hf',
      H'.transfer_mass T.orbits.label u.val.1 (hf u.val.1)]
    exact hm u.val.1

end TwistedOrbits
end Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
