import Langlands.Stabilization.Geometric.LeviDatumRows
import Langlands.Stabilization.Geometric.LeviWeightedTermsProof

/-! # Recovering the weighted orbital sums from the elliptic data -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace CoefficientFamilies

private theorem split_labels {I : Type*} [Finite I] {q : Prop} (f : I ⊕ PLift q → ℂ)
    (z : ℂ) (hz : ∀ h, f (.inr h) = z) :
    (∑ᶠ x, f x) = (∑ᶠ i, f (.inl i)) + if q then z else 0 := by
  have ht : (∑ᶠ h, f (.inr h)) = if q then z else 0 := by
    by_cases h : q
    · rw [ite_eq_left h, finsum_eq_single _ (PLift.up h), hz]
      exact fun i hi => (hi (Subsingleton.elim _ _)).elim
    · rw [ite_eq_right h]
      exact finsum_eq_zero_of_forall_eq_zero fun i => (h i.down).elim
  rw [← ht]
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (PLift q)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

private theorem selected {I : Type*} [Finite I] {J : I → Type*} (U : I → Prop)
    (a : I → ℂ) (f : (Σ i, J i) → ℂ) (hf : {x | U x.1 ∧ f x ≠ 0}.Finite) :
    (∀ i : Subtype U, (Function.support fun j => f ⟨i.val, j⟩).Finite) ∧
    (∑ᶠ i : Subtype U, a i.val * ∑ᶠ j, f ⟨i.val, j⟩) =
      ∑ᶠ x ∈ {x : Σ i, J i | U x.1}, a x.1 * f x := by
  have hj (i : Subtype U) : (Function.support fun j => f ⟨i.val, j⟩).Finite := by
    have hi : Function.Injective (Sigma.mk (β := J) i.val) := by
      intro j k h
      simpa using h
    exact (hf.preimage hi.injOn).subset fun j h => ⟨i.property, h⟩
  refine ⟨hj, ?_⟩
  let := Fintype.ofFinite (Subtype U)
  let s := fun i => (hj i).toFinset
  let φ : (Σ i : Subtype U, J i.val) → (Σ i, J i) := fun x => ⟨x.1.val, x.2⟩
  have hin : Function.Injective φ := by
    rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨k, hk⟩, l⟩ h
    change (⟨i, j⟩ : Sigma J) = ⟨k, l⟩ at h
    cases h
    rfl
  let t := (Finset.univ.sigma s).image φ
  let g := {x : Sigma J | U x.1}.indicator fun x => a x.1 * f x
  have hg : Function.support g ⊆ (t : Set (Sigma J)) := by
    rintro ⟨i,j⟩ h
    by_cases hi : U i
    · have hne : f ⟨i,j⟩ ≠ 0 := by
        intro he
        exact h (by simp [g, hi, he])
      exact Finset.mem_image.mpr ⟨⟨⟨i,hi⟩,j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, (hj ⟨i,hi⟩).mem_toFinset.mpr hne⟩, rfl⟩
    · exact (h (by simp [g, hi])).elim
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset g hg, finsum_eq_sum_of_fintype]
  unfold t
  rw [Finset.sum_image hin.injOn, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [finsum_eq_sum_of_support_subset _ (hj i).coe_toFinset.ge, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Set.indicator_of_mem
    (show φ ⟨i,j⟩ ∈ {x : Sigma J | U x.1} from i.property) (fun x => a x.1 * f x)).symm

end CoefficientFamilies

open CoefficientFamilies OrbitalLevis

theorem leviDatumRows : LeviDatumRowsStatement.{u,v,w,r} := by
  have first : ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
      {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (C : CoefficientFamilies.{u,v,w,r} D) (k : GeometricRange)
      (U : C.proper.reps.Index → Prop) (J : Set D.ΔE) (W : D.ΔE → ℂ),
      {x : C.proper.Pair | U x.1 ∧ C.lower k x * C.pairValue W x ≠ 0}.Finite →
      (G.toMultipleGroup.IsQuasiSplit →
        {δ ∈ J | C.residualCoordinates k δ.1 δ.2 * W δ ≠ 0}.Finite) →
      (C.datumRows k U J W).Supported ∧
      (C.datumRows k U J W).sum =
        (∑ᶠ x ∈ {x : C.proper.Pair | U x.1},
          ((C.proper.aux x.1).weight : ℂ) * C.lower k x * C.pairValue W x) +
        if G.toMultipleGroup.IsQuasiSplit then
          ∑ᶠ δ ∈ J, C.residualCoordinates k δ.1 δ.2 * W δ
        else 0 := by
    intro F _ _ G Z ζ V T D C k U J W hp hi
    let := C.proper.reps.finite
    obtain ⟨hs, he⟩ := selected U (fun e => ((C.proper.aux e).weight : ℂ))
      (fun x : C.proper.Pair => C.lower k x * C.pairValue W x) hp
    constructor
    · rintro (e|q)
      · exact hs e
      · exact ((hi q.down).preimage (Subtype.val_injective (p := (· ∈ J))).injOn).subset
          fun δ h => ⟨δ.property, h⟩
    · simp only [LeviRows.sum, datumRows, LeviDatum, mul_assoc]
      rw [split_labels _ (∑ᶠ δ ∈ J, C.residualCoordinates k δ.1 δ.2 * W δ)]
      · rw [he]
      · intro q
        simp only [one_mul]
        exact finsum_set_coe_eq_finsum_mem J
          (f := fun δ => C.residualCoordinates k δ.1 δ.2 * W δ)
  refine ⟨first, ?_⟩
  intro F _ _ A L W h
  obtain ⟨hf, hw, hc, hv, hn⟩ := h
  obtain ⟨hp, hi, he, hsum, hqs⟩ := (leviWeightedTerms L W).2.2 hf hw hc hv
  have ht (x : A.C.proper.Pair) : L.properWeighted W x =
      ((A.C.proper.aux x.1).weight : ℂ) * A.C.lower orbital x * A.C.pairValue (L.transferred W) x := by
    simp only [properWeighted, pairValue]
    cases (A.C.proper.aux x.1).image x.2 <;> rfl
  obtain ⟨hs, hl⟩ := first A.C orbital (fun _ => True) L.Δ (L.transferred W)
    (hp.subset fun x hx => by
      rw [Function.mem_support, ht, mul_assoc]
      exact mul_ne_zero (by exact_mod_cast hn x.1) hx.2)
    (fun h => (hi h).subset fun _ hδ => hδ.2)
  refine ⟨hs, hl.trans ?_, he, hqs⟩
  rw [← hsum]
  simp only [Set.ofPred_true, finsum_mem_univ, ht, identityWeighted, b]
  split <;> rfl

end Langlands.Stabilization.Geometric
