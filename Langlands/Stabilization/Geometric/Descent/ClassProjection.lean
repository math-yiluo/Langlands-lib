import Langlands.Stabilization.Geometric.Descent.FiniteSimultaneousClasses
import Langlands.Stabilization.Geometric.Descent.SingleProjection
import Langlands.Stabilization.Geometric.Descent.FibreMass

/-! # Central projection as a sum over simultaneous classes -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.RawInvariant

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S} {a : ↥(atLabel q e K) → ℂ}

/-- Values in the orbital basis before division by the central unit stabilizer. -/
def ClassValues (f : RawInvariant χ S) (a : ↥(atLabel q e K) → ℂ) : Prop :=
  ∀ (y : InvariantRow A) (he : y.label = e) (hm : y.rep.pair.Meets S (K y.rep.i)),
    a (ofRow y he hm) = f y.rep y.measure * (y.ratio : ℂ)

theorem ClassValues.unique (ha : f.ClassValues a) {b : ↥(atLabel q e K) → ℂ}
    (hb : f.ClassValues b) (hm : Measured q e K) : a = b := by
  funext c
  obtain ⟨y, he, hl, hy⟩ := hm c
  have h : ofRow y he hl = c := Subtype.ext hy
  rw [← h, ha y he hl, hb y he hl]

theorem ClassValues.compatible (ha : f.ClassValues a) : f.Compatible (q := q) e K := by
  intro y z he hm hn h
  have he' := h.label_eq.symm.trans he
  have hc : ofRow y he hm = ofRow z he' hn := Subtype.ext (ofPair_eq_iff.mpr h)
  rw [← ha y he hm, ← ha z he' hn, hc]

theorem compatible_iff_classValues (hm : Measured q e K) :
    f.Compatible (q := q) e K ↔ ∃! a : ↥(atLabel q e K) → ℂ, f.ClassValues a := by
  constructor
  · intro h
    choose y he hl hy using fun c => hm c
    let a := fun c => f (y c).rep (y c).measure * ((y c).ratio : ℂ)
    have ha : f.ClassValues a := by
      intro z hz hn
      let c := ofRow z hz hn
      exact h (y c) z (he c) (hl c) hn (ofPair_eq_iff.mp (hy c))
    exact ⟨a, ha, fun _ hb => ClassValues.unique hb ha hm⟩
  · rintro ⟨a, ha, _⟩
    exact ha.compatible

namespace ClassValues

variable (ha : f.ClassValues a) (Y : InvariantExpansion A e K) (hy : ∀ j, f.Realized (Y.row j))

include ha hy

theorem mass_eq (j : Y.I) : (Y.row j).mass K =
    (((enumeration Y j).val.unitOrder : ℂ)⁻¹ * a (enumeration Y j)) := by
  have h : (Y.row j).raw = f (Y.row j).rep (Y.row j).measure := hy j
  rw [InvariantRow.mass, h, mul_assoc, ← ha _ (Y.label j) (Y.meets j)]
  rfl

theorem sum_eq : (∑ j, (Y.row j).mass K) =
    ∑ᶠ c : ↥(atLabel q e K), (c.val.unitOrder : ℂ)⁻¹ * a c := by
  let := (finite_of_expansion Y).fintype
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (enumeration Y) _ _ (ha.mass_eq Y hy)

theorem fibreMass_eq (d : RationalFibre q (A.semisimple e)) : Y.fibreMass d =
    ∑ᶠ c : ↥(atLabel q e K), if c.val.project = d.val then (c.val.unitOrder : ℂ)⁻¹ * a c else 0 := by
  let := (finite_of_expansion Y).fintype
  rw [InvariantExpansion.fibreMass, Finset.sum_filter, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (enumeration Y) _ _ fun j => ?_
  have h : Y.index j = d ↔ (enumeration Y j).val.project = d.val :=
    ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  simp only [h, ha.mass_eq Y hy]

end ClassValues

/-- Central projection over the classes themselves. Each class has a measured
representative and the actual sum is finite, even before testing for nonzero values. -/
structure ClassProjection (f : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (e : A.Γ) (K : ∀ i, Levels (G.component i).G) : Prop where
  finite : (atLabel q e K).Finite
  measured : Measured q e K
  vanishes : ∀ y : InvariantRow A, y.label = e → y.rep.pair.Meets S (K y.rep.i) →
    invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s = 0 →
    f y.rep y.measure = 0
  sum : ∃ a : ↥(atLabel q e K) → ℂ, f.ClassValues a ∧
    C.aEll e = ∑ᶠ c : ↥(atLabel q e K), (c.val.unitOrder : ℂ)⁻¹ * a c

theorem projection_iff_classes : f.Projection C e K ↔ f.ClassProjection C e K := by
  rw [projection_iff_single rationalComponentRatio]
  constructor
  · intro h
    obtain ⟨Y, hy, hp⟩ := h.expansion
    have hm := measured_of_expansion Y
    obtain ⟨a, ha, _⟩ := (compatible_iff_classValues hm).mp h.compatible
    exact ⟨finite_of_expansion Y, hm, h.vanishes, a, ha, Eq.trans hp (ha.sum_eq Y hy)⟩
  · intro h
    obtain ⟨Y, hy⟩ := SimultaneousClass.exists_expansion h.finite h.measured f
    obtain ⟨a, ha, hs⟩ := h.sum
    exact ⟨⟨Y, hy, hs.trans (ha.sum_eq Y hy).symm⟩, h.vanishes, ha.compatible⟩

end Langlands.Stabilization.Geometric.Descent.RawInvariant
