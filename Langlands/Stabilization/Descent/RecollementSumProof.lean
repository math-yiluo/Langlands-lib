import Langlands.Stabilization.Descent.RecollementSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Cancellation by a translation with nontrivial character value -/

namespace Langlands.Stabilization.Descent

namespace CentreAssociation

variable {V : Type*} {c : ComponentDiagram V} (d : CentreAssociation c)

/-- Assemble the local connected factors and absorb the Levi factors in the comparison. -/
theorem exists_pair (hs : Function.Surjective c.assemble) {q : ∀ v, d.Q v}
    (hq : d.Adjustable q) : ∃ p, d.family p = q := by
  choose r y hr hy using hq
  obtain ⟨⟨z, t⟩, hz⟩ := hs y
  have hpair : (d.lift z, r) ∈ d.pairs := by
    intro v
    change d.compare (d.lift z) v = d.twist v (r v)
    have hv : c.loc z v * Subgroup.inclusion (c.le_fixed v) (t v) = y v := congrFun hz v
    rw [d.commute, hy, ← hv, map_mul, d.levi, mul_one]
  exact ⟨⟨_, hpair⟩, funext hr⟩

/-- Orthogonality on the target of a surjective projection, with the
character formula given upstairs on representatives. -/
private theorem sum_projection {P Z : Type*} [CommGroup P] [CommGroup Z] [Fintype Z]
    (π : P →* Z) (hπ : Function.Surjective π) (χ : P →* ℂˣ) (f : Z → ℂ)
    (hf : ∀ p, f (π p) = (χ p : ℂ)) (a : P) (ha : χ a ≠ 1) : ∑ z, f z = 0 := by
  have hne : (χ a : ℂ) ≠ 1 := fun h => ha (Units.ext h)
  apply Or.resolve_left _ hne
  apply mul_left_eq_self₀.mp
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (π a)) f)
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨p, rfl⟩ := hπ z
  change (χ a : ℂ) * f (π p) = f (π a * π p)
  rw [← map_mul, hf, hf, map_mul, Units.val_mul]

private theorem detect [Fintype V] {E : V → Type} [∀ v, CommGroup (E v)] [∀ v, Finite (E v)]
    (dual : ∀ v, d.Q v →* (E v →* ℂˣ)) (hd : ∀ v, Function.Surjective (dual v))
    (e : ∀ v, E v) (v : V) (hv : e v ≠ 1) : ∃ q, d.normCharacter dual e q ≠ 1 := by
  classical
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (E v) ℂ hv
  obtain ⟨a, ha⟩ := hd v χ
  refine ⟨Pi.mulSingle v a, ?_⟩
  change (∏ w, dual w ((Pi.mulSingle v a : ∀ w, d.Q w) w) (e w)) ≠ 1
  rw [Fintype.prod_eq_single v, Pi.mulSingle_eq_same, ha]
  · exact hχ
  · intro w hw
    simp [Pi.mulSingle_eq_of_ne hw]

end CentreAssociation

open CentreAssociation

/-- Both character sums vanish in the nonrelevant cases of MW VI.6.10. -/
theorem recollementSum : RecollementSumStatement := by
  intro V _ c d _ hs
  constructor
  · rintro χ f hf ⟨q, hq, hχ⟩
    obtain ⟨a, ha⟩ := d.exists_pair hs hq
    exact sum_projection _ d.translation.rangeRestrict_surjective (χ.comp d.family) f hf a
      (by rw [MonoidHom.comp_apply, ha]; exact hχ)
  intro hadj
  have hall : Function.Surjective d.family := fun q => d.exists_pair hs (hadj q)
  refine ⟨hall, ?_⟩
  rintro _ E _ _ dual hd X _ ε stable N f hstable hnear ⟨v, hv⟩ hf
  refine ⟨{x | N x = N ε}, hnear, fun x hx y hy => (hstable x y hy).symm.trans hx, ?_⟩
  intro x hx
  change N x = N ε at hx
  obtain ⟨q, hq⟩ := d.detect dual hd (N x) v (by rw [hx]; exact hv)
  obtain ⟨a, ha⟩ := hall q
  have hχ : (d.normCharacter dual (N x)).comp d.family a ≠ 1 := by
    rw [MonoidHom.comp_apply, ha]
    exact hq
  have hZ := sum_projection _ d.translation.rangeRestrict_surjective
    ((d.normCharacter dual (N x)).comp d.family) (fun z => f z x) (fun p => hf p x) a hχ
  have hQ := sum_projection d.family hall ((d.normCharacter dual (N x)).comp d.family)
    (fun t => (d.normCharacter dual (N x) t : ℂ)) (fun _ => rfl) a hχ
  exact ⟨hZ.trans hQ.symm, hQ⟩

end Langlands.Stabilization.Descent
