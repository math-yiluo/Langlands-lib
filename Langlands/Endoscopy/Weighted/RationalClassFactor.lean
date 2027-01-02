import Langlands.Endoscopy.Weighted.FrobeniusCentralizer

/-! # Rational coordinates on the class factor of the lift group -/

noncomputable section
universe u
namespace Langlands.Endoscopy.Weighted.FrobeniusCentralizer
set_option autoImplicit false

variable {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J)

/-- Coordinates on all Frobenius-fixed points, before restriction by degree. -/
structure FixedPresentation (T : Type u) [CommGroup T] where
  incl : T →* J
  injective : Function.Injective incl
  image : incl.range = A.boundary.ker

namespace FixedPresentation
variable {A} {T : Type u} [CommGroup T] (E : A.FixedPresentation T)

/-- The rational adeles of degree zero in these coordinates. -/
abbrev degreeZero : Subgroup T := A.zeroDegree.comap E.incl

/-- The rational principal points in these coordinates. -/
abbrev principal : Subgroup T := A.principal.comap E.incl

theorem principal_le : E.principal ≤ E.degreeZero := Subgroup.comap_mono A.principal_zero

theorem degreeZero_map : E.degreeZero.map E.incl = A.fixed := by
  rw [degreeZero, Subgroup.map_comap_eq, E.image, inf_comm, fixed]

theorem principal_map : E.principal.map E.incl = A.principal ⊓ A.fixed := by
  rw [principal, Subgroup.map_comap_eq, E.image, fixed, ← inf_assoc,
    inf_eq_left.mpr A.principal_zero, inf_comm]

variable {K : Subgroup T} (hk : K ≤ E.degreeZero)

include hk in
theorem compact_le : K.map E.incl ≤ A.fixed :=
  (Subgroup.map_mono hk).trans E.degreeZero_map.le

theorem classes (K : Subgroup T) :
    (A.principal ⊓ A.fixed ⊔ K.map E.incl).relIndex A.fixed =
      (E.principal ⊔ K).relIndex E.degreeZero := by
  rw [← E.principal_map, ← E.degreeZero_map, ← Subgroup.map_sup,
    Subgroup.relIndex_map_map_of_injective _ _ E.injective]

theorem units (K : Subgroup T) :
    Nat.card ↥(A.principal ⊓ K.map E.incl) = Nat.card ↥(E.principal ⊓ K) := by
  have hm : (E.principal ⊓ K).map E.incl = A.principal ⊓ K.map E.incl := by
    rw [Subgroup.map_inf _ _ _ E.injective, principal, Subgroup.map_comap_eq, inf_assoc,
      inf_eq_right.mpr (inf_le_right.trans (K.map_le_range E.incl))]
  rw [← hm, Subgroup.card_map_of_injective E.injective]

variable (K : Subgroup T) (hk : K ≤ E.degreeZero)
  (hc : (E.principal ⊔ K).relIndex E.degreeZero ≠ 0)
  (hu : Nat.card ↥(E.principal ⊓ K) ≠ 0)
  [Finite A.coinvariantMap.ker]

/-- The rational class quotient, with the kernel on coinvariants retained as
an explicit multiplicity space. -/
def rationalQuotient : CentralizerQuotient E.degreeZero where
  rational := E.principal.subgroupOf E.degreeZero
  compact := K.subgroupOf E.degreeZero
  classes := by
    rw [← Subgroup.subgroupOf_sup E.principal_le hk]
    exact hc
  units := by
    have h := Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show E.principal ⊓ K ≤ E.degreeZero from inf_le_left.trans E.principal_le)).toEquiv
    exact h.trans_ne hu
  kernel := A.coinvariantMap.ker

/-- The class quotient on the geometric lifts, using the same finiteness
hypotheses in rational coordinates. -/
def liftQuotient : CentralizerQuotient A.lifts :=
  A.quotient (K.map E.incl) (E.compact_le hk)
    ((E.classes K).trans_ne hc) ((E.units K).trans_ne hu)

theorem rational_factor : (E.rationalQuotient K hk hc hu).factor =
    (Nat.card A.coinvariantMap.ker : ℂ) * (E.principal ⊔ K).relIndex E.degreeZero /
      Nat.card ↥(E.principal ⊓ K) := by
  have h := Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show E.principal ⊓ K ≤ E.degreeZero from inf_le_left.trans E.principal_le)).toEquiv
  unfold CentralizerQuotient.factor rationalQuotient
  dsimp only
  rw [← Subgroup.subgroupOf_sup E.principal_le hk]
  exact congrArg (fun n : ℕ => (Nat.card A.coinvariantMap.ker : ℂ) *
    (E.principal ⊔ K).relIndex E.degreeZero / n) h

theorem factor_eq : (E.liftQuotient K hk hc hu).factor =
    (E.rationalQuotient K hk hc hu).factor := by
  rw [liftQuotient, quotient_factor, E.classes, E.units, E.rational_factor]

theorem factor_eq_of_map {U : Subgroup J} (hU : K.map E.incl = U)
    (hfixed : U ≤ A.fixed)
    (hcl : (A.principal ⊓ A.fixed ⊔ U).relIndex A.fixed ≠ 0)
    (hunit : Nat.card ↥(A.principal ⊓ U) ≠ 0) :
    (A.quotient U hfixed hcl hunit).factor = (E.rationalQuotient K hk hc hu).factor := by
  subst U
  exact E.factor_eq K hk hc hu

end FixedPresentation
end Langlands.Endoscopy.Weighted.FrobeniusCentralizer
