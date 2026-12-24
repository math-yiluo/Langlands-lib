import Langlands.Endoscopy.Cover.SignExtension
import Langlands.Endoscopy.Cover.OrbitSign

/-! # Continuous χ-data for a finite admissible signed set -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.CoverDatum

universe u v

section Algebra

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

private abbrev translate (s : Gal(K/F)) := Units.map (s : K →* K)

private theorem representatives : ∃ (r : R → R) (s : R → Gal(K/F)),
    (∀ a, D.act (s a) a = r a) ∧ ∀ τ a, r (D.act τ a) = r a := by
  let orbit (a : R) : {S : Set R // S.Nonempty} :=
    ⟨Set.range (fun τ => D.act τ a), Set.range_nonempty _⟩
  let r (a : R) : R := (orbit a).property.choose
  have hr (a : R) : ∃ τ, D.act τ a = r a := (orbit a).property.choose_spec
  choose s hs using hr
  refine ⟨r, s, hs, fun τ a => ?_⟩
  have he : orbit (D.act τ a) = orbit a := by
    apply Subtype.ext
    apply Set.ext
    intro b
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g * τ, by dsimp only; rw [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g * τ⁻¹, by dsimp only; rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]⟩
  exact congrArg (fun S : {S : Set R // S.Nonempty} => S.property.choose) he

private theorem translate_eq {a : R} {x : Kˣ} (hx : x ∈ D.fieldUnits a)
    {s t : Gal(K/F)} (h : D.act s a = D.act t a) : translate s x = translate t x := by
  have ht : D.act (t⁻¹ * s) a = a := by
    rw [map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact Units.ext ((t.apply_symm_apply (s (x : K))).symm.trans (congrArg t (hx _ ht)))

private theorem translate_field {a : R} {x : Kˣ} (hx : x ∈ D.fieldUnits a) (s : Gal(K/F)) :
    translate s x ∈ D.fieldUnits (D.act s a) := by
  intro t ht
  exact congrArg Units.val (D.translate_eq hx (s := t * s) (t := s)
    (by rw [map_mul, Equiv.Perm.mul_apply, ht]))

private theorem translate_pair {a : R} {x : Kˣ} (hx : x ∈ D.pairUnits a) (s : Gal(K/F)) :
    translate s x ∈ D.pairUnits (D.act s a) := by
  intro t ht
  have he : D.act (s⁻¹ * (t * s)) a = a ∨ D.act (s⁻¹ * (t * s)) a = D.neg a := by
    rw [map_mul, Equiv.Perm.mul_apply, map_mul, Equiv.Perm.mul_apply, map_inv]
    rcases ht with h | h
    · exact Or.inl (by rw [h]; exact Equiv.symm_apply_apply _ _)
    · exact Or.inr (by rw [h, ← D.commute]; exact Equiv.symm_apply_apply _ _)
  exact (s.apply_symm_apply (t (s (x : K)))).symm.trans (congrArg s (hx _ he))

private theorem translate_swap {a : R} {t : Gal(K/F)} (ht : D.act t a = D.neg a)
    (s : Gal(K/F)) : D.act (s * t * s⁻¹) (D.act s a) = D.neg (D.act s a) := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply,
    ht, D.commute]

private theorem translate_norm {a : R} {x : Kˣ} (hx : D.IsNorm a x) (s : Gal(K/F)) :
    D.IsNorm (D.act s a) (translate s x) := by
  obtain ⟨y, hy, t, ht, he⟩ := hx
  refine ⟨translate s y, D.translate_field hy s, s * t * s⁻¹, D.translate_swap ht s, ?_⟩
  change s (x : K) = s (y : K) * s (t (s.symm (s (y : K))))
  rw [he, map_mul, AlgEquiv.symm_apply_apply]

private theorem translate_norm_iff (a : R) (x : Kˣ) (s : Gal(K/F)) :
    D.IsNorm (D.act s a) (translate s x) ↔ D.IsNorm a x := by
  refine ⟨fun h => ?_, fun h => D.translate_norm h s⟩
  have ht := D.translate_norm h s⁻¹
  have he : translate s⁻¹ (translate s x) = x := Units.ext (s.symm_apply_apply _)
  rwa [he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at ht

private theorem norm_pair {a : R} {s : Gal(K/F)} (hs : D.act s a = D.neg a)
    {x : Kˣ} (hx : x ∈ D.fieldUnits a) : x * translate s x ∈ D.pairUnits a := by
  intro t ht
  change t ((x : K) * s x) = (x : K) * s x
  rw [map_mul]
  rcases ht with h | h
  · have hts : t (s (x : K)) = s (x : K) := D.translate_field hx s t (by rw [hs, D.commute, h])
    rw [hts, hx t h]
  · have he : t (x : K) = s (x : K) := congrArg Units.val (D.translate_eq hx (h.trans hs.symm))
    have hts : t (s (x : K)) = x := hx (t * s)
      (by rw [map_mul, Equiv.Perm.mul_apply, hs, D.commute, h, D.invol])
    rw [he, hts, mul_comm]

end Algebra

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  [FiniteDimensional F K] [CharZero F] [LocallyCompactSpace F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

private theorem sign_at (a : R) : ∃ χ : Kˣ →ₜ* ℂˣ,
    (∀ x ∈ D.pairUnits a, χ x = D.normSign a x) ∧ (¬ D.Symmetric a → χ = 1) := by
  by_cases ha : D.Symmetric a
  · obtain ⟨ψ, hc, hψ⟩ := D.exists_pair_sign a
    obtain ⟨s, hs⟩ := ha
    have hn : s ≠ 1 := by
      rintro rfl
      exact D.free a (by simpa using hs.symm)
    obtain ⟨χ, hχ⟩ := SignExtension.exists_extension (D.pairUnits a)
      (fun x hx t _ => hx t) s hn (fun x => x.property s (Or.inr hs)) ψ hc (by
        intro x
        rw [hψ, normSign]
        split_ifs <;> simp)
    exact ⟨χ, fun x hx => (hχ ⟨x, hx⟩).trans (hψ _), fun h => (h ⟨s, hs⟩).elim⟩
  · exact ⟨1, fun x _ => by simp [normSign, ha], fun _ => rfl⟩

/-- Existence of continuous χ-data, chosen to be trivial on asymmetric orbits. -/
theorem exists_continuous_chi : ∃ χ, D.IsChi χ ∧ D.IsContinuous χ := by
  choose ψ hψ htriv using D.sign_at
  obtain ⟨r, s, hs, hr⟩ := D.representatives
  let χ (a : R) : Kˣ →* ℂˣ := (ψ (r a)).toMonoidHom.comp (translate (s a))
  have hg (τ : Gal(K/F)) (a : R) (x : Kˣ) (hx : x ∈ D.fieldUnits a) :
      χ (D.act τ a) (translate τ x) = χ a x := by
    change ψ (r (D.act τ a)) (translate (s (D.act τ a) * τ) x) = ψ (r a) (translate (s a) x)
    rw [hr, D.translate_eq hx (t := s a) (s := s (D.act τ a) * τ)
      (by rw [map_mul, Equiv.Perm.mul_apply, hs, hr, hs])]
  have hq (a : R) (ha : D.Symmetric a) (x : Kˣ) (hx : x ∈ D.pairUnits a) :
      χ a x = if D.IsNorm a x then 1 else -1 := by
    obtain ⟨τ, hτ⟩ := ha
    have hb : D.Symmetric (D.act (s a) a) := ⟨_, D.translate_swap hτ (s a)⟩
    change ψ (r a) (translate (s a) x) = _
    rw [← hs, hψ _ _ (D.translate_pair hx _), normSign, ite_eq_left hb]
    simp only [D.translate_norm_iff]
  have ht (a : R) (ha : ¬ D.Symmetric a) (x : Kˣ) : χ a x = 1 := by
    have hn : ¬ D.Symmetric (r a) := by
      rw [← hs]
      rintro ⟨t, ht⟩
      have he := D.translate_swap ht (s a)⁻¹
      have hs1 : D.act (s a)⁻¹ (D.act (s a) a) = a := by
        rw [map_inv]; exact Equiv.symm_apply_apply _ _
      rw [hs1] at he
      exact ha ⟨_, he⟩
    change ψ (r a) (translate (s a) x) = 1
    rw [htriv _ hn]
    rfl
  refine ⟨fun a => χ a, ⟨⟨fun a x _ y _ => map_mul (χ a) x y, hg, ?_⟩, hq⟩, ?_⟩
  · intro a x hx
    by_cases ha : D.Symmetric a
    · obtain ⟨τ, hτ⟩ := ha
      have h1 := hq a ⟨τ, hτ⟩ _ (D.norm_pair hτ hx)
      have hn : D.IsNorm a (x * translate τ x) := ⟨x, hx, τ, hτ, rfl⟩
      rw [ite_eq_left hn, map_mul] at h1
      have hh := hg τ (D.neg a) x (by
        intro t ht
        rw [D.commute] at ht
        exact hx t (D.invol.injective ht))
      rw [D.commute, hτ, D.invol] at hh
      exact hh.symm.trans (inv_eq_of_mul_eq_one_right h1).symm
    · have hn : ¬ D.Symmetric (D.neg a) := by
        rintro ⟨t, ht⟩
        rw [D.commute] at ht
        exact ha ⟨t, D.invol.injective ht⟩
      rw [ht _ hn, ht _ ha, inv_one]
  · intro a
    have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    have ht : Continuous (s a) := (s a).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have hc : Continuous (translate (s a)) :=
      Units.isEmbedding_val₀.continuous_iff.mpr (ht.comp Units.continuous_val)
    exact ((ψ (r a)).continuous.comp hc).continuousOn

end Langlands.Endoscopy.Cover.CoverDatum
