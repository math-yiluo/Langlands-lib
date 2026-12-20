import Langlands.Endoscopy.Weighted.InvariantLeviDirections
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Integer

/-! # Construction of invariant directions by summing over the based action -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule
open scoped nonZeroDivisors

noncomputable section

namespace LeviDirections

variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}

/-- Assign arbitrary rational values to the simple roots. -/
private theorem prescribe (D : BasedDatum) (w : D.simple → ℚ) :
    ∃ q : D.X →ₗ[ℤ] ℚ, ∀ i : D.simple, q (D.datum.root i) = w i := by
  let v : D.simple → D.XQ := fun i => ratMap D.X (D.datum.root i)
  have hv : LinearIndependent ℚ v :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ) D.base.linearIndepOn_root.linearIndependent
  let b := Module.Basis.span hv
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.constr ℚ w)
  refine ⟨(g.restrictScalars ℤ).comp (ratMap D.X), fun i => ?_⟩
  have h := LinearMap.congr_fun hg (b i)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
    Module.Basis.span_apply] at h
  exact h

/-- Integrality is recovered with one common nonzero denominator. -/
private theorem integral (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (q : X →ₗ[ℤ] ℚ) :
    ∃ z : X →ₗ[ℤ] ℤ, ∀ x y, z x = z y ↔ q x = q y := by
  let b := Module.Free.chooseBasis ℤ X
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ (fun i => q (b i))
  have hz (i) : ∃ a : ℤ, (a : ℚ) = d.val • q (b i) := by
    obtain ⟨a, ha⟩ := hd i
    exact ⟨a, ha⟩
  choose w hw using hz
  let z := b.constr ℤ w
  let c : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap
  have he : c.comp z = d.val • q := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.smul_apply]
    change c (b.constr ℤ w (b i)) = _
    rw [Module.Basis.constr_basis]
    exact hw i
  have hc (x : X) : (z x : ℚ) = (d.val : ℚ) * q x := by
    rw [← zsmul_eq_mul]
    exact LinearMap.congr_fun he x
  have hne : (d.val : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
  exact ⟨z, fun x y => by rw [← Int.cast_inj (α := ℚ), hc, hc, mul_right_inj' hne]⟩

/-- Summing over the group gives nonnegative values on the base, with
zeros precisely on its intersection with the chosen stable set. -/
private theorem onBase (σ : Γ →* D.datum.Aut)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) (S : Set D.I)
    (hs : ∀ g, (σ g).indexEquiv '' S = S) :
    ∃ q : D.X →ₗ[ℤ] ℚ, (∀ g x, q ((σ g).weightEquiv x) = q x) ∧
      ∀ i ∈ D.simple, 0 ≤ q (D.datum.root i) ∧ (q (D.datum.root i) = 0 ↔ i ∈ S) := by
  classical
  let _ := Fintype.ofFinite Γ
  let w : D.I → ℚ := fun i => if i ∈ S then 0 else 1
  obtain ⟨r, hr⟩ := prescribe D (fun i => w i)
  let q := ∑ g : Γ, r.comp (σ g).weightEquiv.toLinearMap
  have hq (x) : q x = ∑ g : Γ, r ((σ g).weightEquiv x) := by
    unfold q
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨q, fun g x => ?_, fun i hi => ?_⟩
  · rw [hq, hq]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a => ?_
    change _ = r ((σ (a * g)).weightEquiv x)
    rw [map_mul]
    rfl
  · have he (g : Γ) : r ((σ g).weightEquiv (D.datum.root i)) = w i := by
      have hi' : (σ g).indexEquiv i ∈ D.simple := hb g ▸ Set.mem_image_of_mem _ hi
      have hs' : (σ g).indexEquiv i ∈ S ↔ i ∈ S := by
        calc
          _ ↔ (σ g).indexEquiv i ∈ (σ g).indexEquiv '' S := by rw [hs g]
          _ ↔ _ := by simp
      have he' : (σ g).weightEquiv (D.datum.root i) = D.datum.root ((σ g).indexEquiv i) := by
        simp [RootPairing.Hom.root_weightMap_apply]
      rw [he']
      exact (hr ⟨_, hi'⟩).trans (by simp [w, hs'])
    rw [hq]
    simp_rw [he]
    have hn := Fintype.card_pos (α := Γ)
    by_cases h : i ∈ S <;> simp [w, h, hn.ne']

/-- The zero set on the roots lies in the span of the simple zeros.
All coordinates of a root in the base have the same weak sign. -/
private theorem face (D : BasedDatum) (S : Set D.I) (q : D.X →ₗ[ℤ] ℚ)
    (h : ∀ i ∈ D.simple, 0 ≤ q (D.datum.root i) ∧ (q (D.datum.root i) = 0 ↔ i ∈ S))
    (i : D.I) (hi : q (D.datum.root i) = 0) :
    D.datum.root i ∈ span ℤ (D.datum.root '' (D.simple ∩ S)) := by
  let L := span ℤ (D.datum.root '' (D.simple ∩ S))
  have aux (x : D.X) (hx : x ∈ AddSubmonoid.closure (D.datum.root '' D.simple)) :
      0 ≤ q x ∧ (q x = 0 → x ∈ L) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨(h j hj).1, fun e => subset_span ⟨j, ⟨hj, (h j hj).2.mp e⟩, rfl⟩⟩
    | zero =>
      rw [map_zero]
      exact ⟨le_rfl, fun _ => L.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun e => ?_⟩
      obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp e
      exact L.add_mem (hx.2 e₁) (hy.2 e₂)
  rcases D.base.root_mem_or_neg_mem i with hp | hn
  · exact (aux _ hp).2 hi
  · exact L.neg_mem_iff.mp ((aux _ hn).2 (by rw [map_neg, hi, neg_zero]))

/-- A stable set determines an invariant integral functional whose zero
roots are exactly the roots in the span of the selected simple roots. -/
private theorem cut (σ : Γ →* D.datum.Aut)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) (S : Set D.I)
    (hs : ∀ g, (σ g).indexEquiv '' S = S) :
    ∃ z : D.X →ₗ[ℤ] ℤ, (∀ g x, z ((σ g).weightEquiv x) = z x) ∧
      ∀ i, z (D.datum.root i) = 0 ↔ D.datum.root i ∈ span ℤ (D.datum.root '' (D.simple ∩ S)) := by
  obtain ⟨q, hq, h⟩ := onBase σ hb S hs
  obtain ⟨z, hz⟩ := integral D.X q
  refine ⟨z, fun g x => (hz _ _).mpr (hq g x), fun i => ?_⟩
  have he := hz (D.datum.root i) 0
  rw [map_zero, map_zero] at he
  refine he.trans ⟨face D S q h i, ?_⟩
  have hle : span ℤ (D.datum.root '' (D.simple ∩ S)) ≤ LinearMap.ker q := by
    rw [span_le]
    rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩
    exact (h j hj).2.mpr hj'
  exact fun hi => hle hi

/-- Copolarization carries the line of each coroot to the line of its
root, so vanishing on simple roots propagates along the coroot span. -/
private theorem vanish (D : BasedDatum) (S : Set D.I) (hS : SimpleCorootsSpan D S)
    (z : D.X →ₗ[ℤ] ℤ) (hz : ∀ i ∈ D.simple ∩ S, z (D.datum.root i) = 0) :
    ∀ i ∈ S, z (D.datum.root i) = 0 := by
  let _ := Fintype.ofFinite D.I
  let r := z.comp D.datum.CoPolarization
  have he (i : D.I) : z (D.datum.root i) = 0 ↔ r (D.datum.coroot i) = 0 := by
    have hn : D.datum.CorootForm (D.datum.coroot i) (D.datum.coroot i) ≠ 0 :=
      (D.datum.flip.posRootForm ℤ).form_apply_root_ne_zero i
    have e := congrArg z (D.datum.corootForm_self_smul_root i)
    rw [map_smul, smul_eq_mul, two_smul, map_add] at e
    change _ = r (D.datum.coroot i) + r (D.datum.coroot i) at e
    rw [← two_mul] at e
    rw [← mul_eq_zero_iff_left hn, e, mul_eq_zero_iff_left (two_ne_zero : (2 : ℤ) ≠ 0)]
  have hle : span ℤ (D.datum.coroot '' S) ≤ LinearMap.ker r := by
    rw [← hS, span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (he j).mp (hz j hj)
  exact fun i hi => (he i).mpr (hle (subset_span (Set.mem_image_of_mem _ hi)))

end LeviDirections

/-- Invariant regular and Levi directions from a finite based action. -/
theorem invariantLeviDirections {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    (σ : Γ →* D.datum.Aut) (S : Set D.I) : InvariantLeviDirectionsStatement σ S := by
  intro hb
  obtain ⟨y, hy, hy'⟩ := LeviDirections.cut σ hb ∅ (fun _ => Set.image_empty _)
  have hreg (i : D.I) : y (D.datum.root i) ≠ 0 := by
    intro hi
    have hm := (hy' i).mp hi
    simp [D.datum.ne_zero i] at hm
  refine ⟨⟨y, hy, hreg⟩, fun hL hS => ⟨?_, y, hy, fun i _ => hreg i⟩⟩
  obtain ⟨z, hz, hz'⟩ := LeviDirections.cut σ hb S hL.2
  refine ⟨z, hz, fun i => ⟨?_, ?_⟩⟩
  · exact LeviDirections.vanish D S hS z
      (fun j hj => (hz' j).mpr (subset_span (Set.mem_image_of_mem _ hj))) i
  · intro hi
    obtain ⟨v, hv⟩ := hL.1
    have hle : span ℤ (D.datum.root '' (D.simple ∩ S)) ≤
        LinearMap.ker (D.datum.toLinearMap.flip v) := by
      rw [span_le]
      rintro _ ⟨j, ⟨_, hj⟩, rfl⟩
      rw [hv] at hj
      exact hj
    rw [hv]
    exact hle ((hz' i).mp hi)

end
end Langlands.Endoscopy.Weighted
