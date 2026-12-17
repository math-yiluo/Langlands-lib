import Langlands.Endoscopy.Weighted.StandardCorootPair
import Mathlib.RingTheory.Flat.Localization

/-! # Matching simple coroots in compatible chambers -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Submodule

noncomputable section

namespace StandardCorootPair

private theorem fullSpan (D : BasedDatum) : SimpleCorootsSpan D Set.univ := by
  rw [SimpleCorootsSpan, Set.inter_univ, Set.image_univ]
  exact D.base.span_int_coroot_support

/-- In the positive monoid, a sum on the face has both summands on the face. -/
private theorem faceSpan (D : BasedDatum) (S : Set D.I) (f : D.Y →ₗ[ℤ] ℚ)
    (hn : ∀ i ∈ D.simple, 0 ≤ f (D.datum.coroot i))
    (hz : ∀ i, i ∈ S ↔ f (D.datum.coroot i) = 0) : SimpleCorootsSpan D S := by
  let L := span ℤ (D.datum.coroot '' (D.simple ∩ S))
  have aux (x : D.Y) (hx : x ∈ AddSubmonoid.closure (D.datum.coroot '' D.simple)) :
      0 ≤ f x ∧ (f x = 0 → x ∈ L) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨hn i hi, fun h => subset_span ⟨i, ⟨hi, (hz i).mpr h⟩, rfl⟩⟩
    | zero => exact ⟨(map_zero f).ge, fun _ => L.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp h
      exact L.add_mem (hx.2 hx0) (hy.2 hy0)
  refine le_antisymm (span_mono (Set.image_mono Set.inter_subset_right)) (span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  have h := (hz i).mp hi
  rcases D.base.coroot_mem_or_neg_mem i with hp | hneg
  · exact (aux _ hp).2 h
  · exact L.neg_mem_iff.mp ((aux _ hneg).2 (by rw [map_neg, h, neg_zero]))

private def vec (D : BasedDatum) (i : D.simple) : D.YQ := ratMap D.Y (D.datum.coroot i)

private theorem independent (D : BasedDatum) : LinearIndependent ℚ (vec D) :=
  Module.Flat.linearIndependent_one_tmul (S := ℚ) D.base.linearIndepOn_coroot.linearIndependent

private theorem line_injective {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : ι → V} (hv : LinearIndependent ℚ v) : Function.Injective (fun i => ℚ ∙ v i) := by
  intro i j h
  change ℚ ∙ v i = ℚ ∙ v j at h
  have hi : v i ∈ ℚ ∙ v j := h ▸ mem_span_singleton_self (v i)
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hi
  exact hv.eq_of_smul_apply_eq_smul_apply 1 a i j one_ne_zero ((one_smul ℚ _).trans ha.symm)

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ}

private theorem matchLines (ψ : Isogeny A B) :
    ∃ e : A.simple ≃ B.simple, ∀ i, ℚ ∙ ψ.push (vec A i) = ℚ ∙ vec B (e i) := by
  let f (i : A.simple) := ℚ ∙ ψ.push (vec A i)
  let g (j : B.simple) := ℚ ∙ vec B j
  have hf : Function.Injective f := line_injective
    ((independent A).map_injOn ψ.push.toLinearMap ψ.push.injective.injOn)
  have hg : Function.Injective g := line_injective (independent B)
  have hr : Set.range f = Set.range g := by
    have h := ψ.simpleCoroots
    rw [CarriesLines, BasedDatum.coroots, BasedDatum.coroots, Set.image_image,
      Set.image_image, Set.image_eq_range, Set.image_eq_range] at h
    exact h
  let t : Set.range f ≃ Set.range g := Equiv.subtypeEquivRight (Set.ext_iff.mp hr)
  let a := (Equiv.ofInjective f hf).trans t
  exact ⟨a.trans (Equiv.ofInjective g hg).symm, fun i =>
    (Equiv.apply_ofInjective_symm hg (a i)).symm⟩

private theorem matchVectors (ψ : Isogeny A B) (p : B.YQ →ₗ[ℚ] ℚ)
    (ha : ∀ i, 0 < p (ψ.push (vec A i))) (hb : ∀ j, 0 < p (vec B j)) :
    ∃ (e : A.simple ≃ B.simple) (c : A.simple → ℚ),
      (∀ i, 0 < c i) ∧ ∀ i, ψ.push (vec A i) = c i • vec B (e i) := by
  obtain ⟨e, he⟩ := matchLines ψ
  have h (i : A.simple) : ψ.push (vec A i) ∈ ℚ ∙ vec B (e i) := by
    rw [← he i]
    exact mem_span_singleton_self _
  choose c hc using fun i => mem_span_singleton.mp (h i)
  refine ⟨e, c, fun i => ?_, fun i => (hc i).symm⟩
  have hi := ha i
  rw [← hc i, map_smul, smul_eq_mul] at hi
  exact pos_of_mul_pos_left hi (hb _).le

private theorem act_vec {D : BasedDatum} (a : D.datum.Aut) (i j : D.simple)
    (h : a.indexEquiv i = j.val) :
    a.coweightEquiv.symm.baseChange ℤ ℚ _ _ (vec D i) = vec D j := by
  have hy : a.coweightEquiv.symm (D.datum.coroot i) = D.datum.coroot j := by
    rw [← h, LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  exact congrArg (ratMap D.Y) hy

/-- Transporting a scaled coroot determines both the new index and its scale. -/
private theorem transport (ρ : CommonAction ψ Γ) (e : A.simple ≃ B.simple) (c : A.simple → ℚ)
    (hp : ∀ i, 0 < c i) (hc : ∀ i, ψ.push (vec A i) = c i • vec B (e i))
    (γ : Γ) (i j : A.simple) (h : (ρ.first γ).indexEquiv i = j.val) :
    (ρ.second γ).indexEquiv (e i) = (e j).val ∧ c i = c j := by
  have hk : (ρ.second γ).indexEquiv (e i) ∈ B.simple :=
    (ρ.compat γ).2.1.le ⟨e i, (e i).property, rfl⟩
  let k : B.simple := ⟨_, hk⟩
  have he := (ρ.compat γ).2.2.2 (vec A i)
  rw [hc, map_smul, act_vec (ρ.second γ) (e i) k rfl,
    act_vec (ρ.first γ) i j h, hc] at he
  have he' := (independent B).eq_of_smul_apply_eq_smul_apply _ _ _ _ (hp i).ne' he
  rw [he'] at he
  exact ⟨congrArg Subtype.val he', (independent B).smul_left_injective (e j) he⟩

private def simpleOrbits {ι : Type*} (s : Set ι) (σ : Γ →* Equiv.Perm ι) : Setoid s where
  r i j := ∃ γ : Γ, σ γ i.val = j.val
  iseqv := {
    refl := fun i => ⟨1, by rw [map_one]; rfl⟩
    symm := by
      rintro i j ⟨γ, h⟩
      exact ⟨γ⁻¹, by rw [map_inv, ← h]; exact (σ γ).symm_apply_apply _⟩
    trans := by
      rintro i j k ⟨γ, h⟩ ⟨δ, h'⟩
      exact ⟨δ * γ, by rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩ }

private theorem levi_stable (M : LeviPair ρ) (γ : Γ) (i j : A.simple)
    (h : (ρ.first γ).indexEquiv i = j.val) : i.val ∈ M.first ↔ j.val ∈ M.first := by
  rw [← h]
  conv_rhs => rw [← M.levi₁.2 γ]
  exact (ρ.first γ).indexEquiv.injective.mem_set_image.symm

end StandardCorootPair

open StandardCorootPair

universe u v w

/-- The compatible positive chamber and the common closed face give a positive
simple matching indexed by the orbits of the first simple system. -/
theorem standardCorootMatching {A : BasedDatum.{u,v,w}} {B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) :
    StandardCorootMatchingStatement M := by
  rintro ⟨p, q, ha, hb, h₁, h₂⟩
  obtain ⟨e, c, hp, hc⟩ := matchVectors ψ p
    (fun i => (ha _ ⟨i, i.property, rfl⟩).1) (fun j => (hb _ ⟨j, j.property, rfl⟩).1)
  have ht := transport ρ e c hp hc
  have hlevi (i : A.simple) : i.val ∈ M.first ↔ (e i).val ∈ M.second := by
    rw [h₁, h₂]
    change q (ψ.push (vec A i)) = 0 ↔ q (vec B (e i)) = 0
    rw [hc, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (hp i).ne']
  let s := simpleOrbits A.simple ((RootPairing.Equiv.indexHom A.datum).comp ρ.first)
  let b : Quotient s → ℚ := Quotient.lift c (by
    rintro i j ⟨γ, h⟩
    exact (ht γ i j h).2)
  let L : Set (Quotient s) := Quotient.lift (fun i : A.simple => i.val ∈ M.first) (by
    rintro i j ⟨γ, h⟩
    exact propext (levi_stable M γ i j h))
  refine ⟨Quotient s, inferInstance, ⟨{
    e := e
    equivariant := fun γ i j h => (ht γ i j h).1
    orbit := Quotient.mk s
    onto := Quotient.mk_surjective
    sameOrbit := fun _ _ => Quotient.eq
    L := L
    levi₁ := fun _ => Iff.rfl
    levi₂ := fun i => (hlevi i).symm
    b := b
    positive := ?_
    scale := hc
    fullSpan₁ := fullSpan A
    fullSpan₂ := fullSpan B
    leviSpan₁ := ?_
    leviSpan₂ := ?_ }⟩⟩
  · exact fun u => Quotient.inductionOn u hp
  · exact faceSpan A M.first (((q.comp ψ.push.toLinearMap).restrictScalars ℤ).comp (ratMap A.Y))
      (fun i hi => (ha _ ⟨i, hi, rfl⟩).2) h₁
  · exact faceSpan B M.second ((q.restrictScalars ℤ).comp (ratMap B.Y))
      (fun i hi => (hb _ ⟨i, hi, rfl⟩).2) h₂

end
end Langlands.Endoscopy.Weighted
