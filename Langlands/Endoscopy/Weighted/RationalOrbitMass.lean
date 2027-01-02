import Langlands.Endoscopy.Weighted.RationalClassFactor
import Langlands.Endoscopy.Weighted.RestrictedCompactLevels
import Langlands.Ngo.Nonstandard.StableMass

/-! # Fixed groupoid mass in rational coordinates -/

noncomputable section
universe u t w r
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily.DegreeCut
open _root_.CategoryTheory GroupoidCardinality Ngo.Nonstandard
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  {R : OrbitFamily S J I} {A : FrobeniusCentralizer R.center} {Λ : Type w}
  (D : R.DegreeCut A Λ) (j : R.center) (K : ∀ i, Subgroup (J i)) (Z : Finset V)
  (H : Levels R A j K Z) (L : ∀ i, I i → Type r)
  (e : ∀ i b, L i b ≃ K i ⧸ (R.level i b).subgroupOf (K i))

/-- Each accepted degree at each matching orbit carries a tuple of local labels. -/
abbrev LabelledHits := Σ p : (D.truncation j).Index, ∀ i : Z, L i.val (p.1.val.val i.val)

variable [Finite A.coinvariantMap.ker] [Finite (D.truncation j).Index]
  (hp : Function.Bijective A.principalFrob) (hf : Function.Bijective (restricted S).frobCoset)
  (hj : j ∈ A.zeroDegree)

include H e in
/-- The fixed groupoid for the twist is finite. Its mass is the class factor
of the lifts times the number of labelled hits. -/
theorem labelled_mass (hk : R.productLevel K ≤ A.fixed)
    (hcl : (A.principal ⊓ A.fixed ⊔ R.productLevel K).relIndex A.fixed ≠ 0)
    (hu : Nat.card ↥(A.principal ⊓ R.productLevel K) ≠ 0) :
    Finite (D.LabelledHits j Z L) ∧
    ∃ h : IsFinite (Endofunctor.IsoAlgebra (D.twist j hp hf hj).functor),
      stableCard h = (A.quotient (R.productLevel K) hk hcl hu).factor *
        Nat.card (D.LabelledHits j Z L) := by
  let P := D.table j K Z H hk hcl hu
  let b : P.CompactPoints ≃ D.LabelledHits j Z L :=
    (D.compactEquiv j K Z H hk hcl hu).trans (R.hitEquiv K A j D Z e).symm
  let a := D.tableEquiv j hp hf hj K Z H hk hcl hu
  refine ⟨Finite.of_equiv _ b, P.fibres.finite.of_equivalence a.symm, ?_⟩
  have ht : stableCard (P.fibres.finite.of_equivalence a.symm) = P.fibres.card :=
    weightedCard_pullback a.symm P.fibres.finite (⟨fun _ => (1 : ℂ), fun _ => rfl⟩)
  rw [ht, P.card_eq, Nat.card_congr b]

variable {T : Type u} [CommGroup T] (E : A.FixedPresentation T) (U : Subgroup T)
  (hk : U ≤ E.degreeZero) (hc : (E.principal ⊔ U).relIndex E.degreeZero ≠ 0)
  (hu : Nat.card ↥(E.principal ⊓ U) ≠ 0) (hU : U.map E.incl = R.productLevel K)

include H e hU in
/-- Transport the entire fixed groupoid count to a rational class quotient
when the rational compact subgroup maps onto the product level. -/
theorem rational_mass :
    Finite (D.LabelledHits j Z L) ∧
    ∃ h : IsFinite (Endofunctor.IsoAlgebra (D.twist j hp hf hj).functor),
      stableCard h = (E.rationalQuotient U hk hc hu).factor * Nat.card (D.LabelledHits j Z L) := by
  have hfixed : R.productLevel K ≤ A.fixed := by rw [← hU]; exact E.compact_le hk
  have hcl : (A.principal ⊓ A.fixed ⊔ R.productLevel K).relIndex A.fixed ≠ 0 := by
    rw [← hU, E.classes]; exact hc
  have hunit : Nat.card ↥(A.principal ⊓ R.productLevel K) ≠ 0 := by
    rw [← hU, E.units]; exact hu
  rw [← E.factor_eq_of_map U hk hc hu hU hfixed hcl hunit]
  exact D.labelled_mass j K Z H L e hp hf hj hfixed hcl hunit

end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily.DegreeCut
