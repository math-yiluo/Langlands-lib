import Langlands.Stabilization.Geometric.Descent.ProjectionMass
import Langlands.Stabilization.Geometric.Descent.InvariantSliceSum
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient

/-! # Mass at a rational semisimple class in the central projection -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantExpansion

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S} (Y : InvariantExpansion A e K)

/-- Add the raw masses of the simultaneous classes projecting to `d`. -/
def fibreMass (d : RationalFibre q (A.semisimple e)) : ℂ :=
  ∑ j with Y.index j = d, (Y.row j).mass K

theorem support_fibreMass_subset :
    Function.support Y.fibreMass ⊆ (Finset.univ.image Y.index : Finset _) := by
  intro d hd
  by_contra h
  apply hd
  exact Finset.sum_eq_zero fun j hj => (h (Finset.mem_image.mpr
    ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)).elim

theorem support_fibreMass : (Function.support Y.fibreMass).Finite :=
  (Finset.univ.image Y.index).finite_toSet.subset Y.support_fibreMass_subset

theorem sum_fibreMass (hp : Y.Projects C) : C.aEll e = ∑ᶠ d, Y.fibreMass d := by
  rw [finsum_eq_sum_of_support_subset _ Y.support_fibreMass_subset]
  exact hp.trans (Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image_of_mem Y.index hi) (fun i => (Y.row i).mass K)).symm

variable (hc : RationalComponentRatioStatement.{u})
    (hp : f.Projection C e K) (hy : ∀ j, f.Realized (Y.row j))

include hp hy in
theorem boundedRep_of_ne_zero
    {d : RationalFibre q (A.semisimple e)} (hd : Y.fibreMass d ≠ 0) :
    Nonempty (RationalFibre.BoundedRep K d) := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain rfl := (Finset.mem_filter.mp hj).2
  let a := (Y.row j).rep
  have hw : invariantWeight (G.component a.i).reductive S (K a.i) a.s ≠ 0 := by
    intro hz
    obtain ⟨b, hb⟩ := hp.support _ (Y.label j) (Y.meets j)
    apply hm
    have he : (Y.row j).raw = f a (Y.row j).measure := hy j
    rw [InvariantRow.mass, he, hb, show invariantWeight (G.component (Y.row j).rep.i).reductive S
      (K (Y.row j).rep.i) (Y.row j).rep.s = 0 from hz, zero_mul, zero_mul, mul_zero, zero_mul]
  obtain ⟨hell, g, hg⟩ := (invariantWeight_ne_zero_iff _ _ _ _).mp hw
  exact ⟨⟨a.i, a.s, a.jordan.1, rfl, (G.boundedOutside_iff a.i).mp a.boundedSS, hell, g, hg⟩⟩

include hc hp hy in
theorem fibreMass_eq (Z : InvariantExpansion A e K) (hz : ∀ j, f.Realized (Z.row j)) :
    Y.fibreMass = Z.fibreMass := by
  choose b hb using fun j => Z.covers (Y.row j).rep (Y.label j) (Y.meets j)
  have he (j : Y.I) : Z.index (b j) = Y.index j := Subtype.ext (hb j).project_eq
  funext d
  refine Finset.sum_bij (fun j _ => b j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he j).trans (Finset.mem_filter.mp hj).2⟩
  · intro j _ k _ h
    apply Y.unique
    have hj := hb j
    rw [h] at hj
    exact (hj.symm hc).trans (hb k) hc
  · intro m hm
    obtain ⟨j, hj⟩ := Y.covers (Z.row m).rep (Z.label m) (Z.meets m)
    have h : b j = m := Z.unique _ _ ((hb j).trans hj hc)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
    rw [← he j, h]
    exact (Finset.mem_filter.mp hm).2
  · intro j _
    exact hp.mass_eq hc (hy j) (hz (b j)) (Y.label j) (Y.meets j) (Z.meets _) ((hb j).symm hc)

variable {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    (W : InvariantSliceRows.{u,v,w,r} f T.arch p)
    (hK : HyperspecialOutside S (K p.i))

include hc hy hK in
theorem exists_uses : ∃ Z : InvariantExpansion A e K, (∀ j, f.Realized (Z.row j)) ∧
    Z.Uses W.rows := by
  have h (j : Y.I) : ∃ y : InvariantRow A, SameRationalClass q S K (Y.row j).key y.key ∧
      y.rep.pair.Meets S (K y.rep.i) ∧ f.Realized y ∧
      (Y.index j = W.data.term.fibre → ∃ b, W.rows.row b = y) := by
    by_cases he : Y.index j = W.data.term.fibre
    · obtain ⟨b, hb, hm⟩ := W.rows.representative hc hK p.bounded W.complete
        (Y.row j) (Y.label j) (Y.meets j) he
      exact ⟨_, hb, hm, W.raw b, fun _ => ⟨b, rfl⟩⟩
    · exact ⟨Y.row j, .refl _, Y.meets j, hy j, fun hd => (he hd).elim⟩
  choose g hr hm hf hw using h
  refine ⟨Y.changeRows hc g hr hm, hf, fun j hj => hw j ?_⟩
  exact (Y.changeRows_index hc g hr hm j).symm.trans hj

include hc hp hy hK in
/-- The normalized rational orbit sum at just this lift equals the portion
of the ambient projection over its semisimple class. -/
theorem fibreMass_eq_value (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v) :
    Y.fibreMass d = W.data.term.value := by
  obtain ⟨Z, hz, hus⟩ := Y.exists_uses hc hy W hK
  obtain ⟨L, hL, hsum⟩ := Z.selection_of_uses W.rows hus
  let x := W.data.term.image
  have hi := q.localSection_mem_quotientLevels (i := p.i) hint x
  have hq := q.toCentralExtension.componentQuotient p.i
  have hs := W.rows.selection_sum hc T.arch hK p.bounded hi (hq.isElliptic_iff hc p.s) hL
  have he : invariantWeight (Q.component (q.index p.i)).reductive S
      (quotientLevels (q.map p.i) (K p.i)) x = 1 := by
    exact (hq.invariantWeight_eq_of_bounded hc T.arch hK p.bounded hi).symm.trans
      (ite_eq_left ⟨p.elliptic, p.g, p.conjugates⟩)
  have hw := hsum (fun y => y.mass K)
  rw [W.data.fibre] at hw
  rw [Y.fibreMass_eq hc hp hy Z hz]
  exact hw.trans (hs.trans ((congrArg (· * W.data.term.value) he).trans (one_mul _)))

end Langlands.Stabilization.Geometric.Descent.InvariantExpansion
