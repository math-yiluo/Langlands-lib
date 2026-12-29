import Langlands.Endoscopy.Weighted.ProductTwists
import Langlands.Endoscopy.Weighted.PresentedTwistMass

/-! # Chamber hits from tests on measured representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells.TwistedOrbits
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting Langlands.Ngo.Nonstandard
open Langlands.GroupoidCardinality GMFamily DegreeFibre
open scoped Classical CategoryTheory.MonObj
universe u w x t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 18000

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} {A : B.ChamberCells R}
  {m : ℂ} (T : A.TwistedOrbits m)
  {Y M : Type*} [Group Y] [MulAction Y M] {σ : Y ≃* Y} {τ : M ≃ M}
  (ha : ∀ g z, τ (g • z) = σ g • τ z)
  (glue : T.P →* Y) (f : T.M → M) (H : ActionPresentation glue f)
  (hσ : ∀ g, glue (T.σ g) = σ (glue g)) (hτ : ∀ z, f (T.τ z) = τ (f z))
  {W : Type*} [CommGroup W] (κ : Y →* W) (hκ : ∀ g, κ (σ g) = κ g)
  {S : Type*} [AddCommGroup S] (u₀ : S → W) (hu : Function.Injective u₀)

/-- A class index independent of the parameter of truncation. On unused classes
an arbitrary extension of the inverse on the image suffices. -/
def classIndex (c : B.C) : S := -Function.invFun u₀ (κ (glue (T.twist c)))

include hσ hκ in
theorem component (z : TwistedPoint T.σ T.τ T.compatible) :
    κ (glue z.twist) = κ (glue (T.twist (A.cellAt T.compatible T.orbits.label z).1)) := by
  let y := ActionCategory.objEquiv T.P _ z
  let c := A.cellAt T.compatible T.orbits.label z
  obtain ⟨a⟩ := T.orbits.arrow y
  let g : T.P := a.hom
  have h : g • z = (T.orbits.rep c).back := a.map_val
  have ht : g * z.twist * (T.σ g)⁻¹ = T.twist c.1 :=
    (congrArg TwistedPoint.twist h).trans (T.index c)
  change _ = κ (glue (T.twist c.1))
  rw [← ht, map_mul, map_mul, map_inv, hσ, map_mul, map_mul, map_inv, hκ, mul_inv_cancel_comm]

variable (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) (ξ : ↥(V ⊓ Lᗮ))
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
  (ht : ∀ x, t₀ (τ x) = t₀ x)
  (huinc : ∀ g, u₀ (idx (Langlands.GroupTheory.twistClass
    (geometricFrobeniusOnPoints k G.toGrp) g)).toAdd = κ (inc g))

include H hτ hr ht in
omit [Finite k] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] in
private theorem in_image (z : TwistedPoint T.σ T.τ T.compatible) : glue z.twist ∈ inc.range := by
  let := geometricAction k G a
  have hfix : glue z.twist • τ (f z.point) = f z.point := by rw [← hτ, ← H.act, z.fixed]
  apply (hr.kernel _).mpr
  apply Multiplicative.toAdd.injective
  apply add_left_cancel (a := t₀ (τ (f z.point)))
  rw [← hr.height, hfix, ht]
  exact (add_zero _).symm

include H hr in
omit [Finite k] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] in
private theorem all_translates
    (hc : ∀ (c : A.CellIndex) (g : Y), g • f (T.orbits.rep c).back.point ∈ Set.range j ↔
      A.HitAdmissible L Q Γ ξ c (t₀ (g • f (T.orbits.rep c).back.point)))
    (z : TwistedPoint T.σ T.τ T.compatible) (g : Y) : g • f z.point ∈ Set.range j ↔
      A.HitAdmissible L Q Γ ξ (A.cellAt T.compatible T.orbits.label z) (t₀ (f z.point) + (d g).toAdd) := by
  let := geometricAction k G a
  let y := ActionCategory.objEquiv T.P _ z
  let c := A.cellAt T.compatible T.orbits.label z
  obtain ⟨a₀⟩ := T.orbits.arrow y
  let p : T.P := a₀.hom
  have h : p • z = (T.orbits.rep c).back := a₀.map_val
  have he : (g * (glue p)⁻¹) • f (T.orbits.rep c).back.point = g • f z.point := by
    rw [← h]
    change (g * (glue p)⁻¹) • f (p • z.point) = _
    rw [H.act, mul_smul, inv_smul_smul]
  have hs := hc c (g * (glue p)⁻¹)
  rw [he, hr.height] at hs
  exact hs

/-- It suffices to check the cut on global translates of the chosen points.
The class map is computed from the gluing of the prescribed twists. -/
def hits (b : ℂ) (q r : ℕ) (hn : (neutralOrder k G k : ℂ) = b * (q : ℂ)^r * m)
    (hc : ∀ (c : A.CellIndex) (g : Y), g • f (T.orbits.rep c).back.point ∈ Set.range j ↔
      A.HitAdmissible L Q Γ ξ c (t₀ (g • f (T.orbits.rep c).back.point))) :
    TwistAverage.HitLabelling k G idx a A L Q Γ (T.classIndex glue κ u₀) ξ b q r := by
  let mass := T.orbits.normalized _ _ _ _ hn
  refine A.presentedHitLabelling L Q Γ _ ξ ha k G idx a inc d j t₀ hr hj hi ht
    T.compatible H hσ hτ T.orbits.label b q r (T.all_translates glue f H L Q Γ ξ k G a inc d j t₀ hr hc)
    κ hκ u₀ hu huinc ?_ mass.choose mass.choose_spec
  intro z
  obtain ⟨g,hg⟩ := T.in_image glue f H hτ L Γ k G a inc d j t₀ hr ht z
  unfold classIndex
  rw [neg_neg, ← T.component glue hσ κ hκ z, ← hg, ← huinc, Function.leftInverse_invFun hu]

end Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells.TwistedOrbits
