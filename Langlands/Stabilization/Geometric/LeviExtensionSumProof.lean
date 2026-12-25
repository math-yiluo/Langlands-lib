import Langlands.Stabilization.Geometric.LeviExtensionSum
import Langlands.Stabilization.Geometric.LeviRearrangementProof

/-! # The auxiliary and extension sums on one test -/

noncomputable section

open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace LeviExtensionSum

private theorem split_sigma {I : Type*} [Finite I] {J : I → Type*} [∀ i, Finite (J i)]
    (f : (Σ i, J i) → ℂ) : (∑ᶠ x, f x) = ∑ᶠ i, ∑ᶠ j, f ⟨i, j⟩ := by
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

private theorem combine {T I : Type*} [Finite T] (w : T → ℂ) (b : I → ℂ) (v : T → I → ℂ)
    (hs : ∀ t, (Function.support fun i => b i * v t i).Finite) :
    (Function.support fun i => b i * ∑ᶠ t, w t * v t i).Finite ∧
    (∑ᶠ t, w t * ∑ᶠ i, b i * v t i) = ∑ᶠ i, b i * ∑ᶠ t, w t * v t i := by
  constructor
  · apply (Set.finite_iUnion hs).subset
    intro i hi
    by_contra h
    apply hi
    dsimp only
    rw [mul_finsum]
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    have hz : b i * v t i = 0 := not_ne_iff.mp fun hn => h (Set.mem_iUnion.mpr ⟨t, hn⟩)
    rw [mul_left_comm, hz, mul_zero]
  · let _ := Fintype.ofFinite T
    simp only [mul_finsum, finsum_eq_sum_of_fintype]
    rw [sum_finsum_comm]
    · apply finsum_congr
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    · intro t _
      exact (hs t).subset fun _ hi => right_ne_zero_of_mul hi

variable {E : Type u} [Finite E] {D : LeviExtensionSum.{u,v,w,r} E}
    {ι : E → ℂ} {S : ∀ e, D.Prime e → ℂ}

private theorem classes_finite (C : D.PairClasses.{u,v,w,r,s} ι S) : Finite C.P := by
  let _ := D.finitePrime
  have h : Function.Surjective C.left := by
    intro p
    obtain ⟨e⟩ := C.leftLabels p
    have ha (X : MarkedAction) : X.Orbit := ⟨X.point, MulAction.mem_orbit_self _⟩
    let x := e.symm (ha (C.X p).outer, ha (C.X p).prime.levis)
    exact ⟨x.val, x.property⟩
  exact Finite.of_surjective _ h

private theorem left_sum (C : D.PairClasses.{u,v,w,r,s} ι S) (gap : E → ℂ)
    (h : ∀ e, gap e = ∑ᶠ j, D.primeRatio e j * S e j) :
    (∑ᶠ e, ι e * gap e) = ∑ᶠ x, (C.X (C.left x)).leftWeight * C.s (C.left x) := by
  let _ := D.finitePrime
  rw [split_sigma]
  apply finsum_congr
  intro e
  rw [h, mul_finsum]
  apply finsum_congr
  intro j
  rw [LeviPairOrbit.leftWeight, ← C.groupWeight, ← C.primeWeyl, ← C.leftValue, mul_assoc]

omit [Finite E] in
private theorem right_sum (C : D.PairClasses.{u,v,w,r,s} ι S) (hs : D.Supported) :
    (∑ᶠ x, (C.X (C.right x)).rightWeight * C.s (C.right x)) =
      ∑ᶠ R, D.ratio R * D.aggregate R (D.B R) := by
  let _ := D.finiteStar
  let _ := D.finiteDatum
  let _ := D.finiteExtension
  rw [split_sigma]
  apply finsum_congr
  intro R
  rw [split_sigma, aggregate, mul_finsum]
  apply finsum_congr
  intro d
  have he := (combine (D.extensionWeight R d) (D.coeff R d) (D.value R d) (hs R d)).2
  unfold B
  rw [← he, mul_finsum, mul_finsum]
  apply finsum_congr
  intro t
  rw [LeviPairOrbit.rightWeight, ← C.starWeyl, ← C.leviWeight, ← C.extension, ← C.rightValue]
  simp only [auxiliary, mul_assoc]

end LeviExtensionSum

open LeviExtensionSum

theorem leviExtensionSum : LeviExtensionSumStatement.{u,v,w,r,s} := by
  rintro E _ D ι gap S hs ⟨C⟩ hg
  let _ := D.finiteExtension
  let _ := classes_finite C
  refine ⟨fun R d => (combine (D.extensionWeight R d) (D.coeff R d) (D.value R d) (hs R d)).1, ?_⟩
  rw [left_sum C gap hg, ← right_sum C hs]
  exact ((leviRearrangement.{s,max u v,max v w,s}.2.2 C.left C.right).1 C.X
    C.leftLabels C.rightLabels C.s (Set.toFinite _)).2.2

end Langlands.Stabilization.Geometric
