import Langlands.Stabilization.Geometric.Descent.DiagonalLifts
import Langlands.Stabilization.Geometric.Descent.CentralLabelUnits
import Langlands.Stabilization.Geometric.Descent.RationalOrbitSum

/-! # Rational conjugation on the invariant unipotent basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric.Descent.LocalDescendant

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {q : GlobalCentralExtension G Q} {i : G.Index} {s : (G.component i).points} {k : H.Indices S}
    (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- Global rational components acting by their localizations on unipotent labels. -/
def rationalAction : RationalComponents (Q.component (q.index i)).reductive
    (rationalPoints.map (q.map i) s) →* Equiv.Perm ↥(D.ΓunipAt k) :=
  h.action.comp (q.diagonalComponent S i s)

/-- The action of a specified rational conjugator, expressed on test functions. -/
def Carries (g : (G.component i).points) (a b : ↥(D.ΓunipAt k)) : Prop :=
  ∃ l : localLifts q (q.quotientAt S i s), l.val = G.rationalAt S i g ∧
    ∀ f t, ConjugateTest (d.testValues T) l f t → D.invariant b.val f = D.invariant a.val t

theorem carries_iff (g : (G.component i).points)
    (c : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s))
    (hg : (q.toCentralExtension.componentQuotient i).ProjectsTo s g c) (a b : ↥(D.ΓunipAt k)) :
    d.Carries g a b ↔ d.rationalAction h c a = b := by
  obtain ⟨l, hl, he⟩ := q.localLift_of_projectsTo S i s g c hg
  change _ ↔ h.action (q.diagonalComponent S i s c) a = b
  rw [← he, h.action_projection, h.translate_eq_iff]
  constructor
  · rintro ⟨l', hl', ht⟩
    obtain rfl : l' = l := Subtype.ext (hl'.trans hl.symm)
    exact ht
  · intro ht
    exact ⟨l, hl, ht⟩

/-- Equivalence of a central translate and a second pair, with a common semisimple lift `s`. -/
def Translated (z : rationalPoints q.kernel.Z.toGrp) (a b : ↥(D.ΓunipAt k)) : Prop :=
  ∃ g : (G.component i).points, g⁻¹ * s * g = rationalPoints.map (q.kernel.embed i) z * s ∧
    d.Carries g a b

theorem translated_iff (z : rationalPoints q.kernel.Z.toGrp) (a b : ↥(D.ΓunipAt k)) :
    d.Translated z a b ↔ (q.toCentralExtension.componentQuotient i).TransportsLabel s
      (d.rationalAction h) z a b := by
  constructor
  · rintro ⟨g, hg, ht⟩
    obtain ⟨c, hc⟩ := (q.toCentralExtension.componentQuotient i).projectsTo_of_conjugate s z g hg
    exact ⟨g, hg, c, hc, (d.carries_iff h g c hc a b).mp ht⟩
  · rintro ⟨g, hg, c, hc, ht⟩
    exact ⟨g, hg, (d.carries_iff h g c hc a b).mpr ht⟩

/-- Orbit relation under the global central units. -/
def SameUnitOrbit (K : Levels (G.component i).G) (a b : ↥(D.ΓunipAt k)) : Prop :=
  ∃ z ∈ centralUnits S (q.kernel.embed i) K, d.Translated z a b

/-- The central stabilizer of the simultaneous class. -/
def unitStabilizer (K : Levels (G.component i).G) (a : ↥(D.ΓunipAt k)) :
    Set (rationalPoints q.kernel.Z.toGrp) :=
  {z | z ∈ centralUnits S (q.kernel.embed i) K ∧ d.Translated z a a}

/-- Stabilizer in the rational components of the centralizer upstairs. -/
def liftStabilizer (a : ↥(D.ΓunipAt k)) : Subgroup (RationalComponents (G.component i).reductive s) :=
  componentStabilizer ((d.rationalAction h).comp
    ((q.toCentralExtension.componentQuotient i).liftComponentMap s)) a

theorem mem_liftStabilizer (a : ↥(D.ΓunipAt k)) (c : rationalPoints
    (fullCentralizer (G.component i).reductive s).group) :
    IdentityComponent.rationalComponentProjection _ c ∈ d.liftStabilizer h a ↔
      d.Carries (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom c) a a :=
  (d.carries_iff h _ _ ((q.toCentralExtension.componentQuotient i).projectsTo_liftComponentMap
    s c) a a).symm

theorem rationalAction_mem {a b : ↥(D.ΓunipAt k)} (hb : b ∈ d.invariantOrbit D a)
    (c : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)) :
    d.rationalAction h c b ∈ d.invariantOrbit D a := by
  rw [← (d.invariantOrbit_eq_iff h b a).mpr hb, d.invariantOrbit_eq h b]
  exact ⟨q.diagonalComponent S i s c, rfl⟩

variable {K : Levels (G.component i).G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hs : BoundedOutside S s) (hc : RationalComponentRatioStatement.{u})

include hS hK hs hc in
theorem sameUnitOrbit_iff (a b : ↥(D.ΓunipAt k)) :
    d.SameUnitOrbit K a b ↔ ∃ c, d.rationalAction h c a = b := by
  rw [← (q.toCentralExtension.componentQuotient i).unitRelated_iff s hS hK hs (d.rationalAction h) hc]
  simp only [SameUnitOrbit, CentralQuotient.UnitRelated, d.translated_iff h]

include hS hK hs in
theorem unitStabilizer_eq (a : ↥(D.ΓunipAt k)) : d.unitStabilizer K a =
    (centralLabelStabilizer (d.rationalAction h)
      ((q.toCentralExtension.componentQuotient i).displacement s hc) a : Set _) := by
  rw [← (q.toCentralExtension.componentQuotient i).stabilizingUnits_eq s hS hK hs
    (d.rationalAction h) hc]
  ext z
  simp only [unitStabilizer, CentralQuotient.stabilizingUnits, Set.mem_ofPred_eq, d.translated_iff h]

include hS hK hs hc in
/-- Pass from a sum with both stabilizers to the normalized sum over distinct local labels. -/
theorem unitOrbit_sum {I : Type v} (l : Finset I) (r : I → ↥(D.ΓunipAt k))
    (a : ↥(D.ΓunipAt k)) (f : D.Γ → ℂ)
    (hr : ∀ j ∈ l, r j ∈ d.invariantOrbit D a)
    (hi : ∀ j ∈ l, ∀ m ∈ l, d.SameUnitOrbit K (r j) (r m) → j = m)
    (hcover : ∀ b ∈ d.invariantOrbit D a, f b.val ≠ 0 → ∃ j ∈ l, d.SameUnitOrbit K (r j) b)
    (hf : ∀ j ∈ l, ∀ b, d.SameUnitOrbit K (r j) b → f b.val = f (r j).val) :
    (∑ j ∈ l, (Nat.card (d.unitStabilizer K (r j)) : ℂ)⁻¹ *
      ((Nat.card (d.liftStabilizer h (r j)) : ℂ)⁻¹ * f (r j).val)) =
    d.normalizedRationalOrbit (q.index i) (rationalPoints.map (q.map i) s) h f a := by
  let p := q.toCentralExtension.componentQuotient i
  have he : Function.Injective (p.liftComponentMap s) :=
    (hc F _ _ _ _ _ p s).2.1
  have hu := d.sameUnitOrbit_iff h hS hK hs hc
  simp_rw [d.unitStabilizer_eq h hS hK hs hc]
  refine componentOrbit_sum (d.rationalAction h) (p.liftComponentMap s) (p.displacement s hc)
    he (p.displacement_ker s hc) (d.invariantOrbit_finite h a).toFinset l r (fun b => f b.val)
    ?_ ?_ ?_ ?_
  · intro j hj c
    exact (Set.Finite.mem_toFinset _).mpr (d.rationalAction_mem h (hr j hj) c)
  · intro j hj m hm c heq
    exact hi j hj m hm ((hu _ _).mpr ⟨c, heq⟩)
  · intro b hb hne
    obtain ⟨j, hj, hb'⟩ := hcover b ((Set.Finite.mem_toFinset _).mp hb) hne
    exact ⟨j, hj, (hu _ _).mp hb'⟩
  · intro j hj c
    exact hf j hj _ ((hu _ _).mpr ⟨c, rfl⟩)

end Langlands.Stabilization.Geometric.Descent.LocalDescendant
