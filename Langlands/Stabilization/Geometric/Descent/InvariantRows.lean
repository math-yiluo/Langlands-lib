import Langlands.Stabilization.Geometric.Descent.PointStabilizers
import Langlands.Stabilization.Geometric.Descent.RowConjugation

/-! # Regrouping the projected unipotent rows at a fixed semisimple lift -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric.Descent.LocalDescendant

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {i : G.Index} {s : (G.component i).points}
    (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))
    {B : Type t} {P : D.UnipotentLifts B} (N : NormalizedRows P k)

/-- One representative of each simultaneous class occurring among the rows in the
chosen local orbit. Equivalence is tested on the points of the normalized lifts. -/
structure RowRepresentatives (K : Levels (G.component i).G) (x : ↥(D.ΓunipAt k))
    (L : Finset B) : Prop where
  mem : ∀ b ∈ L, (N.lift b).label ∈ d.invariantOrbit D x
  unique : ∀ b ∈ L, ∀ m ∈ L, d.UnitEquivalent K (N.lift b) (N.lift m) → b = m
  covers : ∀ b, (N.lift b).label ∈ d.invariantOrbit D x →
    ∃ m ∈ L, d.UnitEquivalent K (N.lift m) (N.lift b)

variable {K : Levels (G.component i).G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hs : BoundedOutside S s) (hc : RationalComponentRatioStatement.{u})
    (hn : ∀ b, d.Transportable (N.lift b))

include h hS hK hs hc hn in
theorem rowRepresentatives_exists [Finite B] (x : ↥(D.ΓunipAt k)) :
    ∃ L, d.RowRepresentatives N K x L := by
  let A := RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)
  let := MulAction.compHom ↥(D.ΓunipAt k) (d.rationalAction h)
  let f (b : B) := MulAction.orbit A (N.lift b).label
  let X : Set B := {b | (N.lift b).label ∈ d.invariantOrbit D x}
  have hf (b m : B) : d.UnitEquivalent K (N.lift b) (N.lift m) ↔ f b = f m := by
    rw [d.unitEquivalent_iff h K _ _ (hn b) (N.detects m), d.sameUnitOrbit_iff h hS hK hs hc]
    exact (MulAction.orbit_eq_iff (G := A) (a := (N.lift m).label)
      (b := (N.lift b).label)).symm.trans eq_comm
  have surj : X.SurjOn f (f '' X) := Set.Subset.rfl
  obtain ⟨U, hu, hi, he⟩ := surj.exists_subset_injOn_image_eq
  let hU := Set.toFinite U
  refine ⟨hU.toFinset, ?_, ?_, ?_⟩
  · exact fun _ hb => hu ((Set.Finite.mem_toFinset _).mp hb)
  · intro b hb m hm hbm
    exact hi ((Set.Finite.mem_toFinset _).mp hb) ((Set.Finite.mem_toFinset _).mp hm) ((hf b m).mp hbm)
  · intro b hb
    have hmem : f b ∈ f '' U := he.symm ▸ Set.mem_image_of_mem f (show b ∈ X from hb)
    obtain ⟨m, hm, hmb⟩ := hmem
    exact ⟨m, (Set.Finite.mem_toFinset _).mpr hm, (hf m b).mpr hmb⟩

variable [Fintype B] {C : CoefficientFamilies.{u,v,w,r} D} {a : B → ℂ}
    (R : RowProjection P C a k) (ht : d.RowTransport N a)

include R in
theorem exists_row_of_aEll_ne_zero (e : ↥(D.ΓunipAt k)) (he : C.aEll e.val ≠ 0) :
    ∃ b, (N.lift b).label = e := by
  by_contra hn
  apply he
  rw [(N.projectsAt_iff C a e).mp (R.all e)]
  exact Finset.sum_eq_zero fun b hb => (hn ⟨b, (Finset.mem_filter.mp hb).2⟩).elim

/-- The two inverse stabilizer orders of the rational expansion, applied to the
projected coefficient of the descendant. -/
def projectedMass (K : Levels (G.component i).G) (C : CoefficientFamilies.{u,v,w,r} D)
    (b : B) : ℂ :=
  (Nat.card (d.pointUnitStabilizer K (N.lift b)) : ℂ)⁻¹ *
    ((Nat.card (d.pointStabilizer (N.lift b)) : ℂ)⁻¹ * C.aEll (N.lift b).label.val)

include hS hK hs hc hn R ht in
theorem projectedMass_sum {x : ↥(D.ΓunipAt k)} {L : Finset B}
    (hL : d.RowRepresentatives N K x L) :
    (∑ b ∈ L, d.projectedMass N K C b) =
      d.normalizedRationalOrbit (q.index i) (rationalPoints.map (q.map i) s) h C.aEll x := by
  have hu (b m : B) := d.unitEquivalent_iff h K _ _ (hn b) (N.detects m)
  have hm (b : B) : d.projectedMass N K C b =
      (Nat.card (d.unitStabilizer K (N.lift b).label) : ℂ)⁻¹ *
      ((Nat.card (d.liftStabilizer h (N.lift b).label) : ℂ)⁻¹ * C.aEll (N.lift b).label.val) := by
    rw [projectedMass, d.pointUnitStabilizer_eq h K _ (hn b) (N.detects b),
      d.pointStabilizer_eq h _ (hn b) (N.detects b)]
    rfl
  simp_rw [hm]
  refine d.unitOrbit_sum h hS hK hs hc L (fun b => (N.lift b).label) x C.aEll hL.mem ?_ ?_ ?_
  · exact fun b hb m hm hbm => hL.unique b hb m hm ((hu b m).mpr hbm)
  · intro e he hne
    obtain ⟨b, rfl⟩ := exists_row_of_aEll_ne_zero N R e hne
    obtain ⟨m, hm, hmb⟩ := hL.covers b he
    exact ⟨m, hm, (hu m b).mp hmb⟩
  · intro b _ e he
    obtain ⟨c, rfl⟩ := (d.sameUnitOrbit_iff h hS hK hs hc _ _).mp he
    exact d.aEll_rationalAction h N R ht c _

end Langlands.Stabilization.Geometric.Descent.LocalDescendant
