import Langlands.Stabilization.Geometric.Descent.PairTranslation
import Langlands.Stabilization.Geometric.Descent.ProjectionMass

/-! # Checking central projection with a single expansion -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.RawInvariant

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

/-- The coefficient in the chosen distribution basis is independent of the simultaneous
representative and orbital measure, before dividing by the number of central units. -/
def Compatible (f : RawInvariant χ S) (e : A.Γ) (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ y z : InvariantRow A, y.label = e → y.rep.pair.Meets S (K y.rep.i) →
    z.rep.pair.Meets S (K z.rep.i) → SameRationalClass q S K y.key z.key →
    f y.rep y.measure * (y.ratio : ℂ) = f z.rep z.measure * (z.ratio : ℂ)

/-- One finite projection identity together with tests involving only the raw family. -/
structure SingleProjection (f : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (e : A.Γ) (K : ∀ i, Levels (G.component i).G) : Prop where
  expansion : ∃ Y : InvariantExpansion A e K, (∀ j, f.Realized (Y.row j)) ∧ Y.Projects C
  vanishes : ∀ y : InvariantRow A, y.label = e → y.rep.pair.Meets S (K y.rep.i) →
    invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s = 0 →
    f y.rep y.measure = 0
  compatible : f.Compatible (q := q) e K

theorem support_iff (y : InvariantRow A) : f.Support K y ↔
    (invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s = 0 →
      f y.rep y.measure = 0) := by
  constructor
  · rintro ⟨b, hb⟩ h
    rw [hb, h, zero_mul, zero_mul]
  · intro h
    let w := invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s
    by_cases hw : w = 0
    · exact ⟨0, by rw [h hw, mul_zero]⟩
    have hn := mul_ne_zero hw (inv_ne_zero (y.rep.pair.stabilizer_ne_zero S))
    exact ⟨_, (mul_div_cancel₀ (f y.rep y.measure) hn).symm⟩

variable (hc : RationalComponentRatioStatement.{u})

include hc in
theorem Projection.compatible (hp : f.Projection C e K) : f.Compatible (q := q) e K := by
  intro y z he hm hn h
  have ha := hp.mass_eq hc (y := { y with raw := f y.rep y.measure })
    (z := { z with raw := f z.rep z.measure }) rfl rfl he hm hn h
  change (Nat.card (y.rep.pair.unitStabilizer S q.kernel (K y.rep.i)) : ℂ)⁻¹ *
    f y.rep y.measure * (y.ratio : ℂ) =
    (Nat.card (z.rep.pair.unitStabilizer S q.kernel (K z.rep.i)) : ℂ)⁻¹ *
    f z.rep z.measure * (z.ratio : ℂ) at ha
  have hs : y.rep.pair.unitStabilizer S q.kernel (K y.rep.i) =
      z.rep.pair.unitStabilizer S q.kernel (K z.rep.i) := h.unitStabilizer_eq hc
  rw [hs, mul_assoc, mul_assoc] at ha
  exact mul_left_cancel₀ (inv_ne_zero (z.rep.pair.unitStabilizer_ne_zero hc q S (K z.rep.i))) ha

include hc in
theorem Compatible.mass_eq (hf : f.Compatible (q := q) e K) {y z : InvariantRow A}
    (hy : f.Realized y) (hz : f.Realized z) (he : y.label = e)
    (hm : y.rep.pair.Meets S (K y.rep.i)) (hn : z.rep.pair.Meets S (K z.rep.i))
    (h : SameRationalClass q S K y.key z.key) : y.mass K = z.mass K := by
  have hs : y.rep.pair.unitStabilizer S q.kernel (K y.rep.i) =
      z.rep.pair.unitStabilizer S q.kernel (K z.rep.i) := h.unitStabilizer_eq hc
  unfold Realized at hy hz
  rw [InvariantRow.mass, InvariantRow.mass, hs, hy, hz, mul_assoc, mul_assoc, hf y z he hm hn h]

include hc in
theorem Compatible.projects (hf : f.Compatible (q := q) e K)
    {Y : InvariantExpansion A e K} (hy : ∀ j, f.Realized (Y.row j)) (hp : Y.Projects C)
    (Z : InvariantExpansion A e K) (hz : ∀ j, f.Realized (Z.row j)) : Z.Projects C := by
  choose b hb using fun j => Z.covers (Y.row j).rep (Y.label j) (Y.meets j)
  apply Eq.trans hp
  refine Finset.sum_bij (fun j _ => b j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j _ k _ h
    apply Y.unique
    have hj := hb j
    rw [h] at hj
    exact (hj.symm hc).trans (hb k) hc
  · intro m _
    obtain ⟨j, hj⟩ := Y.covers (Z.row m).rep (Z.label m) (Z.meets m)
    exact ⟨j, Finset.mem_univ _, Z.unique _ _ ((hb j).trans hj hc)⟩
  · intro j _
    exact hf.mass_eq hc (hy j) (hz (b j)) (Y.label j) (Y.meets j) (Z.meets _) ((hb j).symm hc)

include hc in
theorem projection_iff_single : f.Projection C e K ↔ f.SingleProjection C e K := by
  constructor
  · intro hp
    obtain ⟨Y, hY⟩ := hp.finite
    exact ⟨⟨Y, hY, hp.projects Y hY⟩, fun y he hm => (support_iff y).mp (hp.support y he hm),
      hp.compatible hc⟩
  · intro hs
    obtain ⟨Y, hY, hp⟩ := hs.expansion
    exact ⟨⟨Y, hY⟩, fun y he hm => (support_iff y).mpr (hs.vanishes y he hm),
      hs.compatible.projects hc hY hp⟩

end Langlands.Stabilization.Geometric.Descent.RawInvariant
