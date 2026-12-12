import Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness

/-! # A common annihilator for specialization along a finite central map -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.RealReductive.ParabolicPair

open private finiteOrbit_of_finiteAlgHom from
  Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The ideal imposing a character on the image of an algebra homomorphism. -/
def centralSpecializationIdeal (c : A →ₐ[ℂ] B) (χ : A →ₐ[ℂ] ℂ) : Ideal B :=
  Ideal.span (Set.range fun a => c a - algebraMap ℂ B (χ a))

/-- Specialization of a finite algebra map at a character gives a finite-dimensional
quotient. Its defining ideal kills every module on which the image acts by the
prescribed scalars. -/
def CofiniteCentralSpecializationStatement : Prop :=
  ∀ (c : A →ₐ[ℂ] B), c.Finite → ∀ χ : A →ₐ[ℂ] ℂ,
    Module.Finite ℂ (B ⧸ centralSpecializationIdeal c χ) ∧
      ∀ {W : Type w} [AddCommGroup W] [Module ℂ W]
        (act : B →ₐ[ℂ] Module.End ℂ W) (x : W),
        (∀ a, act (c a) x = χ a • x) → ∀ z ∈ centralSpecializationIdeal c χ, act z x = 0

theorem cofiniteCentralSpecialization : CofiniteCentralSpecializationStatement.{u, w}
    (A := A) (B := B) := by
  intro c hc χ
  let J := centralSpecializationIdeal c χ
  let Q := B ⧸ J
  let p := Ideal.Quotient.mkₐ ℂ J
  have hspecial (a : A) : p (c a) = algebraMap ℂ Q (χ a) := by
    rw [← p.commutes (χ a)]
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, rfl⟩)
  constructor
  · let act : B →ₐ[ℂ] Module.End ℂ Q := (Algebra.lmul ℂ Q).comp p
    have hact (a : A) : act (c a) 1 = χ a • (1 : Q) := by
      change p (c a) * 1 = χ a • (1 : Q)
      rw [hspecial, Algebra.smul_def]
    have hfin := finiteOrbit_of_finiteAlgHom (W := Q) c hc act 1 χ hact
    have hsurj : Function.Surjective fun b : B => act b 1 := by
      intro y
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨b, (mul_one (p b)).trans hb⟩
    rw [hsurj.range_eq, Submodule.span_univ] at hfin
    exact FiniteDimensional.of_surjective (⊤ : Submodule ℂ Q).subtype
      (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)
  · intro W _ _ act x hact z hz
    let I : Ideal B :=
      { carrier := {b | act b x = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change act (a + b) x = 0
          rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
        smul_mem' := fun a b hb => by
          change act (a * b) x = 0
          rw [map_mul, Module.End.mul_apply, hb, map_zero] }
    have hle : J ≤ I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change act (c a - algebraMap ℂ B (χ a)) x = 0
      rw [map_sub, LinearMap.sub_apply, hact, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, sub_self]
    exact hle hz

end Langlands.RealReductive.ParabolicPair
