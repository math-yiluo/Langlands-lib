import Langlands.Ngo.Local.CameralNormalization.Algebra
import Langlands.Ngo.Local.CameralNormalization
import Langlands.Ngo.Local.PointedOrbitDescentProof

/-! # Inertia orbits in the normalized algebra -/

set_option autoImplicit false
noncomputable section

open Langlands.LocalField.TameLaurent
open Langlands.CommutativeAlgebra
open scoped TensorProduct

namespace Langlands.Ngo.Local.CameralNormalization

universe u v

variable {K : Type u} [Field K] {W : Type v} [Group W] (π : Inertia K →* W)

local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K
local notation "L" => (monodromyField π)
local notation "D" => (branchIntegers π)

variable [IsGalois (LaurentSeries K) (monodromyField π)]

/-- Inertia preserves integral elements in the fixed field. -/
private def translate (σ : Inertia K) : D →ₐ[R] D :=
  (((AlgEquiv.restrictNormalHom L σ).restrictScalars R).toAlgHom).mapIntegralClosure

private theorem translate_val (σ : Inertia K) (d : D) :
    branchValue (translate π σ d) = σ (branchValue d) :=
  AlgEquiv.restrictNormalHom_apply (monodromyField π) σ d.val

/-- Extend one integral value to an equivariant function supported on the inertia image. -/
private theorem supported (d : D) :
    ∃ p : W → D, (∀ (σ : Inertia K) w, σ (branchValue (p w)) = branchValue (p (π σ * w))) ∧
      p 1 = d ∧ ∀ w, w ∉ π.range → p w = 0 := by
  classical
  let p (w : W) : D := if hw : w ∈ π.range then translate π hw.choose d else 0
  have hp (σ : Inertia K) : branchValue (p (π σ)) = σ (branchValue d) := by
    have h : π σ ∈ π.range := ⟨σ, rfl⟩
    dsimp only [p]
    rw [dite_eq_left h, translate_val]
    have hk : σ⁻¹ * h.choose ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h.choose_spec, inv_mul_cancel]
    have hf := (IntermediateField.mem_fixedField_iff _ _).mp d.val.property _ hk
    apply (σ⁻¹).injective
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel]
    exact hf
  have hz (w : W) (h : w ∉ π.range) : p w = 0 := dite_eq_right h
  refine ⟨p, ?_, ?_, hz⟩
  · intro σ w
    by_cases hw : w ∈ π.range
    · obtain ⟨τ, rfl⟩ := hw
      rw [← map_mul, hp, hp, AlgEquiv.mul_apply]
    · rw [hz w hw, hz _ (fun h => hw ((π.range.mul_mem_cancel_left ⟨σ, rfl⟩).mp h))]
      exact map_zero σ
  · apply Subtype.ext
    apply Subtype.ext
    simpa only [map_one, AlgEquiv.one_apply] using hp 1

variable {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] (ρ : W →* (C →ₐ[PowerSeries K] C))
local notation "A" => LaurentSeries K ⊗[PowerSeries K] C
local notation "B" => (NormalizedCover.algebra (PowerSeries K) (LaurentSeries K) C)
local notation "α" => NormalizedCover.genericAction (LaurentSeries K) ρ
local notation "β" => NormalizedCover.action (LaurentSeries K) ρ

variable [Finite W] [FiniteDimensional (LaurentSeries K) (monodromyField π)]

/-- Restrict evaluation to integers. Descent gives the integral orbit property,
and the functions supported on the distinguished orbit separate its complement. -/
theorem integral_orbit [FiniteDimensional F A]
    (y : A →ₐ[F] GeometricClosure K) (hd : Module.finrank F A = Nat.card W)
    (hi : Function.Injective (fun w => y.comp (α w)))
    (hy : ∀ (σ : Inertia K) (a : A), σ (y a) = y (α (π σ) a)) :
    ∃ r : B →ₐ[R] D, (∀ z : B, branchValue (r z) = y z.val) ∧
    (∀ d : D, ∃ z : B, r z = d ∧ ∀ w, w ∉ π.range → r (β w z) = 0) ∧
    ∀ p : W → D, (∀ (σ : Inertia K) w, σ (branchValue (p w)) = branchValue (p (π σ * w))) →
      ∃! z : B, ∀ w, r (β w z) = p w := by
  let x : A →ₐ[F] L := y.codRestrict (monodromyField π).toSubalgebra (by
    intro z
    apply (IntermediateField.mem_fixedField_iff π.ker (y z)).mpr
    intro σ hσ
    have hπ : π σ = 1 := hσ
    rw [hy, hπ, map_one, AlgHom.one_apply])
  have ht : Function.Injective (fun w => x.comp (α w)) := by
    intro w v heq
    apply hi
    exact AlgHom.ext fun z => congrArg Subtype.val (DFunLike.congr_fun heq z)
  let r : B →ₐ[R] D := (x.restrictScalars R).mapIntegralClosure
  refine ⟨r, fun _ => rfl, ?_⟩
  have he (σ : Inertia K) (a : A) : AlgEquiv.restrictNormalHom L σ (x a) = x (α (π σ) a) := by
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hy σ a
  obtain ⟨-, hdesc, hint⟩ := pointedOrbitDescent α x (AlgEquiv.restrictNormalHom L) π hd ht
    (AlgEquiv.restrictNormalHom_surjective (GeometricClosure K)) he
  suffices hh : ∀ p : W → D, (∀ (σ : Inertia K) w,
      σ (branchValue (p w)) = branchValue (p (π σ * w))) →
      ∃! z : B, ∀ w, r (β w z) = p w by
    refine ⟨fun d => ?_, hh⟩
    obtain ⟨p, hp, h1, hz⟩ := supported π d
    obtain ⟨z, h, -⟩ := hh p hp
    refine ⟨z, ?_, fun w hw => (h w).trans (hz w hw)⟩
    simpa only [map_one, AlgHom.one_apply] using (h 1).trans h1
  intro p hp
  obtain ⟨a, ha, hu⟩ := (hdesc (fun w => (p w).val)).mpr (by
    intro σ w
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hp σ w)
  have hw (w : W) : x (α w a) = (p w).val := congrFun ha w
  have ha' : IsIntegral R a := (hint R a).mpr fun w => (hw w).symm ▸ (p w).property
  exact ⟨⟨a, ha'⟩, fun w => Subtype.ext (hw w), fun z hz =>
    Subtype.ext (hu z.val (funext fun w => congrArg Subtype.val (hz w)))⟩

/-- The unique residue on the pointed branch has stabilizer the image of inertia.
All other residues come from its translates. -/
theorem residue_orbit (c : Coordinates K L) (r : B →ₐ[R] D)
    (he : ∀ (σ : Inertia K) z, σ (branchValue (r z)) = branchValue (r (β (π σ) z)))
    (hs : ∀ d : D, ∃ z : B, r z = d ∧ ∀ w, w ∉ π.range → r (β w z) = 0)
    (hi : ∀ z : B, (∀ w, r (β w z) = 0) → z = 0) :
    letI := discResidue K
    ∃ s : D →ₐ[R] K, Function.Surjective s ∧
      (∀ w, (∀ z, s (r (β w z)) = s (r z)) ↔ w ∈ π.range) ∧
      (∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = s (r (β w z))) := by
  have hres := unique_residue c
  let _ := discResidue K
  obtain ⟨s, hsur, hu⟩ := hres
  refine ⟨s, hsur, fun w => ⟨?_, ?_⟩, ?_⟩
  · intro hw
    by_contra hn
    obtain ⟨z, hz, h⟩ := hs 1
    have hh := hw z
    rw [hz, h w hn, map_one, map_zero] at hh
    exact zero_ne_one hh
  · rintro ⟨σ, rfl⟩ z
    have hh : r (β (π σ) z) = translate π σ (r z) := by
      apply Subtype.ext
      apply Subtype.ext
      exact (he σ z).symm.trans (translate_val π σ (r z)).symm
    rw [hh]
    exact DFunLike.congr_fun (hu (s.comp (translate π σ))) (r z)
  · refine residue_of_quotients (fun w => r.comp (β w)) ?_ hi s hu
    intro w d
    obtain ⟨z, hz, -⟩ := hs d
    refine ⟨β w⁻¹ z, ?_⟩
    rw [AlgHom.comp_apply, ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgHom.one_apply, hz]

/-- Combine integral descent with the description of all closed points. -/
theorem orbit [FiniteDimensional F A] (c : Coordinates K L)
    (y : A →ₐ[F] GeometricClosure K) (hd : Module.finrank F A = Nat.card W)
    (hi : Function.Injective (fun w => y.comp (α w)))
    (hy : ∀ (σ : Inertia K) (a : A), σ (y a) = y (α (π σ) a)) :
    letI := discResidue K
    ∃ (r : B →ₐ[R] D) (s : D →ₐ[R] K), (∀ z : B, branchValue (r z) = y z.val) ∧
      Function.Surjective r ∧
      (∀ (σ : Inertia K) z, σ (branchValue (r z)) = branchValue (r (β (π σ) z))) ∧
      (∀ p : W → D, (∀ (σ : Inertia K) w, σ (branchValue (p w)) = branchValue (p (π σ * w))) →
        ∃! z : B, ∀ w, r (β w z) = p w) ∧
      Function.Surjective s ∧
      (∀ w, (∀ z, s (r (β w z)) = s (r z)) ↔ w ∈ π.range) ∧
      (∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = s (r (β w z))) := by
  obtain ⟨r, hv, hs, horb⟩ := integral_orbit π ρ y hd hi hy
  have he (σ : Inertia K) (z : B) :
      σ (branchValue (r z)) = branchValue (r (β (π σ) z)) := by
    rw [hv, hv]
    exact hy σ z.val
  have hsep (z : B) (hz : ∀ w, r (β w z) = 0) : z = 0 := by
    apply (horb (fun _ => 0) (fun σ _ => map_zero σ)).unique hz
    intro w
    rw [map_zero, map_zero]
  obtain ⟨s, hsur, hres⟩ := residue_orbit π ρ c r he hs hsep
  exact ⟨r, s, hv, fun d => (hs d).imp fun _ hz => hz.1, he, horb, hsur, hres⟩

end Langlands.Ngo.Local.CameralNormalization
