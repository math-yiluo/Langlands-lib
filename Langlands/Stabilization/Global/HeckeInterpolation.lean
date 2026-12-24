import Langlands.Stabilization.Global.HeckeDecomposition

/-! # Finite interpolation by spherical multipliers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global.HeckeSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {S : Finset (FinitePlace F)}

/-- A local characteristic function distinguishes any two distinct level families. -/
theorem exists_basis_distinguishing {a b : U.Family S} (hab : a ≠ b) :
    ∃ h : U.BasisTest S, h.value a ≠ h.value b := by
  by_contra! same
  apply hab
  have eq : a.value = b.value := by
    funext v hv
    have good : v ∉ U.bad := fun h => hv (a.good h)
    apply U.separates v good
    funext g
    obtain ⟨s, hs⟩ := (U.character v good (a.value v hv)).1 g
    exact same ⟨v, hv, g, s, hs⟩
  cases a
  cases b
  cases eq
  rfl

/-- Multiply the transform of a word sum by the affine function `x ↦ r*x + s`
of a local double-coset eigenvalue. -/
def affineMul (b : U.BasisTest S) (r s : ℂ) (h : U.SphericalTest S) : U.SphericalTest S :=
  h.map (fun w => (r * w.1, b :: w.2)) ++ h.map (fun w => (s * w.1, w.2))

theorem transform_affineMul (b : U.BasisTest S) (r s : ℂ) (h : U.SphericalTest S)
    (c : U.Family S) :
    transform (affineMul b r s h) c = (r * b.value c + s) * transform h c := by
  induction h with
  | nil => simp [affineMul, transform]
  | cons w h ih =>
    simp only [transform, affineMul, List.map_append, List.map_cons, List.prod_cons,
      List.sum_append, List.sum_cons] at ih ⊢
    linear_combination ih

private theorem interpolate_one (a : U.Family S) (z : ℂ) (s : Finset (U.Family S))
    (ha : a ∉ s) : ∃ h : U.SphericalTest S,
      transform h a = z ∧ ∀ b ∈ s, transform h b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[(z, [])], by simp [transform], by simp⟩
  | @insert b s _ ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨h, he, hz⟩ := ih ha.2
    obtain ⟨d, hd⟩ := exists_basis_distinguishing ha.1
    let r := (d.value a - d.value b)⁻¹
    refine ⟨affineMul d r (-(r * d.value b)) h, ?_, ?_⟩
    · rw [transform_affineMul, he, ← sub_eq_add_neg, ← mul_sub,
        inv_mul_cancel₀ (sub_ne_zero.mpr hd), one_mul]
    · intro c hc
      rw [transform_affineMul]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp
      · rw [hz c hc, mul_zero]

/-- Interpolate arbitrary complex values on a finite set of level families. -/
theorem transform_interpolate (s : Finset (U.Family S)) (v : U.Family S → ℂ) :
    ∃ h : U.SphericalTest S, ∀ a ∈ s, transform h a = v a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨k, hk, hz⟩ := interpolate_one a (v a - transform h a) s ha
    refine ⟨k ++ h, fun b hb => ?_⟩
    have add : transform (k ++ h) b = transform k b + transform h b := by
      simp [transform]
    rw [add]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hk, sub_add_cancel]
    · rw [hz b hb, zero_add, hh b hb]

variable [IsAffine G.X.left] {D : HeckeData F G}
  {V : Finset (FinitePlace F)} {I : D.space →ₗ[ℂ] ℂ} {P : U.LevelParts D}

/-- A single convolution extracts a regrouped coefficient. The multiplier also
selects the same fibre on any prescribed finite set of extra families. -/
theorem ExpandsAt.project (E : ExpandsAt V I P) (hS : V ⊆ S) (f : D.atLevel U.K S)
    {Q : Type*} (q : ↥(U.CAAt D S) → Q) (c : Q) (s : Set (U.CAAt D S)) (hs : s.Finite) :
    ∃ (h : U.SphericalTest S) (g : D.atLevel U.K S),
      g.val = convolve h f.val ∧ I (includeLevel g) = (P S f).mapDomain q c ∧
      ∀ a ∈ s, transform h a.val = if q a = c then 1 else 0 := by
  let t := (P S f).support ∪ hs.toFinset
  let v : U.Family S → ℂ := fun a =>
    if ha : a ∈ U.CAAt D S then (if q ⟨a, ha⟩ = c then 1 else 0) else 0
  obtain ⟨h, hh⟩ := transform_interpolate (t.image Subtype.val) v
  have val (a : U.CAAt D S) (ha : a ∈ t) :
      transform h a.val = if q a = c then 1 else 0 := by
    rw [hh _ (Finset.mem_image_of_mem _ ha)]
    simp [v, a.property]
  obtain ⟨g, hg, eg⟩ := E.eigen S hS f h
  refine ⟨h, g, hg, ?_, fun a ha => val a (Finset.mem_union_right _ (hs.mem_toFinset.mpr ha))⟩
  have sub : (P S g).support ⊆ (P S f).support := by
    intro a ha
    rw [Finsupp.mem_support_iff, eg] at ha
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ha)
  rw [← E.total S hS g, Finsupp.sum_of_support_subset _ sub _ (by simp),
    Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [eg, val a (Finset.mem_union_left _ ha), Finsupp.single_apply]
  by_cases e : q a = c <;> simp [e]

end Langlands.Stabilization.Global.HeckeSpectrum
