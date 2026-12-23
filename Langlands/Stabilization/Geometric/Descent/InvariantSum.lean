import Langlands.Stabilization.Geometric.Descent.InvariantExpansion

/-! # The invariant sum and comparison of its individual fibres -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

/-- The choices at the rational semisimple classes in (1.4). The inner term
is needed only where the quotient weight is nonzero. -/
structure InvariantSum (A : DistributionBasis χ S T) (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) where
  levels : ∀ j, Levels (Q.component j).G
  projects : ∀ i, levels (q.index i) = quotientLevels (q.map i) (K i)
  rep : ∀ c : RationalFibre q (A.semisimple e), (Q.component c.val.1).points
  represents : ∀ c, ConjClasses.mk (rep c) = c.val.2.val
  term : ∀ c, fibreWeight q (A.semisimple e) levels rep c ≠ 0 → InvariantTerm.{u,v,w,r} A e
  atClass : ∀ c h, (term c h).fibre = c
  bounded : ∀ c h, BoundedOutside S (term c h).s
  integral : ∀ c h, ∀ᶠ v in cofinite, localSection (term c h).image v ∈
    quotientLevels (q.map (term c h).i) (K (term c h).i) v

namespace InvariantSum

variable (Z : InvariantSum.{u,v,w,r} A e K)

abbrev weight := fibreWeight q (A.semisimple e) Z.levels Z.rep

def inner (c : RationalFibre q (A.semisimple e)) : ℂ :=
  if h : Z.weight c ≠ 0 then (Z.term c h).value else 0

def value : ℂ := rationalDescentSum q (A.semisimple e) Z.levels Z.rep Z.inner

theorem inner_eq (c : RationalFibre q (A.semisimple e)) (h : Z.weight c ≠ 0) :
    Z.inner c = (Z.term c h).value := dif_pos h

variable (Y : InvariantExpansion A e K)

/-- Support from the raw descent formula, and choices of compatible rows and
measures at the classes with nonzero weight. -/
structure Compatible : Prop where
  raw : ∀ j, ∃ a : ℂ, (Y.row j).raw = invariantWeight
    (G.component (Y.row j).rep.i).reductive S (K (Y.row j).rep.i) (Y.row j).rep.s *
      (Nat.card ((Y.row j).rep.pair.stabilizer S) : ℂ)⁻¹ * a
  uses : ∀ c (h : Z.weight c ≠ 0), ∃ W : (Z.term c h).Rows K, Y.Uses W

variable (hclass : ∀ j (x y : (Q.component j).points), IsConj x y →
      invariantWeight (Q.component j).reductive S (Z.levels j) x =
      invariantWeight (Q.component j).reductive S (Z.levels j) y)
    (hell : ∀ i (s : (G.component i).points), (G.component i).Semisimple s →
      (IsElliptic (G.component i).reductive s ↔
        IsElliptic (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)))

include hclass in
theorem weight_image (c : RationalFibre q (A.semisimple e))
    {i : G.Index} (s : (G.component i).points) (hs : (G.component i).Semisimple s)
    (he : c.val = ⟨q.index i, RationalSS.ofPoint (rationalPoints.map (q.map i) s)
      (hs.map (q.map i))⟩) : Z.weight c = invariantWeight (Q.component (q.index i)).reductive
        S (quotientLevels (q.map i) (K i)) (rationalPoints.map (q.map i) s) := by
  rcases c with ⟨c, hc⟩
  change c = _ at he
  subst c
  rw [← Z.projects i]
  exact hclass _ _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp (Z.represents _))

variable (hy : Z.Compatible Y)

include hclass hell hy in
theorem raw_zero (j : Y.I) (hz : Z.weight (Y.index j) = 0) : (Y.row j).raw = 0 := by
  let p := (Y.row j).rep
  rw [Z.weight_image hclass _ p.s p.jordan.1 rfl] at hz
  have hz' : invariantWeight (G.component p.i).reductive S (K p.i) p.s = 0 := by
    by_contra h
    obtain ⟨he, g, hg⟩ := (invariantWeight_ne_zero_iff _ _ _ _).mp h
    apply (invariantWeight_ne_zero_iff _ _ _ _).mpr
      ⟨(hell p.i p.s p.jordan.1).mp he, AdelicGroupPoints.map F _ _ (q.map p.i) g, ?_⟩ hz
    simp only [ConjugatesOutside, AdelicGroupPoints.atPlace_map, localSection_map,
      ← map_inv, ← map_mul]
    exact fun v hv => Subgroup.mem_map_of_mem _ (hg v hv)
  obtain ⟨a, ha⟩ := hy.raw j
  rw [ha, show invariantWeight (G.component (Y.row j).rep.i).reductive S (K (Y.row j).rep.i)
    (Y.row j).rep.s = 0 from hz', zero_mul, zero_mul]

include hclass hell hy in
theorem fibre_sum (hc : RationalComponentRatioStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : ∀ i, HyperspecialOutside S (K i)) (c : RationalFibre q (A.semisimple e)) :
    (∑ j with Y.index j = c, (Y.row j).mass K) = Z.weight c * Z.inner c := by
  by_cases h : Z.weight c = 0
  · rw [h, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hz : Z.weight (Y.index j) = 0 := (Finset.mem_filter.mp hj).2.symm ▸ h
    rw [InvariantRow.mass, Z.raw_zero Y hclass hell hy j hz, mul_zero, zero_mul]
  · let X := Z.term c h
    obtain ⟨W, hw⟩ := hy.uses c h
    obtain ⟨L, hL, hsum⟩ := Y.selection_of_uses W hw
    have hs := W.selection_sum hc hS (hK X.i) (Z.bounded c h) (Z.integral c h)
      (hell X.i X.s X.semisimple) hL
    have hw' := Z.weight_image hclass c X.s X.semisimple (congrArg Subtype.val (Z.atClass c h).symm)
    have hr := hsum (fun y => y.mass K)
    rw [Z.atClass c h] at hr
    rw [Z.inner_eq c h, hw', hr]
    exact hs

end InvariantSum
end Langlands.Stabilization.Geometric.Descent
