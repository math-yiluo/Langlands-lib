import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCorner
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateIdempotentProof

/-! # The matrix-unit summand of a virtual field action -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem matrix_corner {R M : Type} [Ring R] [Algebra ℚ R] [Field M] [NumberField M]
    (ρ : M →ₐ[ℚ] R) {m : ℕ} (u : Matrix (Fin m) (Fin m) M ≃ₐ[ℚ]
      Subalgebra.centralizer ℚ (Set.range ρ)) (hm : 0 < m)
    (hu : ∀ a, (u (Matrix.scalar _ a)).val = ρ a) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ (∀ a, Commute (ρ a) e) ∧
      ∀ f : R, (∀ a, Commute (ρ a) f) → ∃ a : M, e * f * e = ρ a * e := by
  let i : Fin m := ⟨0, hm⟩
  let P := Matrix.single i i (1 : M)
  have hP : P * P = P := by simp [P]
  have hcomm := (u P).property
  rw [Subalgebra.mem_centralizer_iff] at hcomm
  refine ⟨(u P).val, ?_, ?_, fun a => hcomm (ρ a) ⟨a, rfl⟩, ?_⟩
  · exact congrArg Subtype.val ((map_mul u P P).symm.trans (congrArg u hP))
  · intro h
    have he : u P = 0 := Subtype.ext h
    have hzero := u.injective (he.trans (map_zero u).symm)
    have ht := congrArg (fun z => z i i) hzero
    simp [P] at ht
  intro f hf
  have h : f ∈ Subalgebra.centralizer ℚ (Set.range ρ) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    exact hf a
  obtain ⟨T, hT⟩ := u.surjective ⟨f, h⟩
  have eq : P * T * P = Matrix.scalar _ (T i i) * P := by
    ext j k
    by_cases hk : k = i
    · subst k
      by_cases hj : j = i
      · subst j; simp [P, Matrix.scalar_apply]
      · unfold P
        rw [Matrix.mul_single_apply_same, Matrix.mul_single_apply_same,
          Matrix.single_mul_apply_of_ne _ _ _ _ _ hj]
        simp [Matrix.scalar_apply, hj]
    · exact (Matrix.mul_single_apply_of_ne _ _ _ _ _ hk _).trans
        (Matrix.mul_single_apply_of_ne _ _ _ _ _ hk _).symm
  refine ⟨T i i, ?_⟩
  have He := congrArg u eq
  rw [map_mul, map_mul, map_mul, hT] at He
  rw [← hu]
  exact congrArg Subtype.val He

private theorem restrict_field {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {X Y : C} {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End X)
    (q : X ⟶ Y) (j : Y ⟶ X) (hj : j ≫ q = 𝟙 Y) (e : End X) (he : e ≠ 0)
    (hq : q ≫ j = e.asHom) (hc : ∀ a, Commute (ρ a) e)
    (hcorner : ∀ f : End X, (∀ a, Commute (ρ a) f) → ∃ a : M, e * f * e = ρ a * e) :
    ∃ τ : M →ₐ[ℚ] End Y, Function.Injective τ ∧ (∀ a, (τ a).asHom = j ≫ (ρ a).asHom ≫ q) ∧
      ∀ f : End Y, f ∈ τ.range ↔ ∀ a, Commute (τ a) f := by
  have h a : e.asHom ≫ (ρ a).asHom = (ρ a).asHom ≫ e.asHom := congrArg End.asHom (hc a).eq
  have h₁ a : (j ≫ (ρ a).asHom ≫ q) ≫ j = j ≫ (ρ a).asHom := by
    rw [Category.assoc, Category.assoc, hq, ← h, ← hq, ← Category.assoc, ← Category.assoc, hj, Category.id_comp]
  have h₂ a : q ≫ j ≫ (ρ a).asHom ≫ q = (ρ a).asHom ≫ q := by
    rw [← Category.assoc, hq, ← Category.assoc, h, ← hq, Category.assoc, Category.assoc,
      hj, Category.comp_id]
  let τ : M →+* End Y := {
    toFun a := End.of (j ≫ (ρ a).asHom ≫ q)
    map_zero' := by apply End.ext; simp
    map_one' := by apply End.ext; simp [hj]
    map_add' a b := by apply End.ext; simp [Preadditive.add_comp, Preadditive.comp_add]
    map_mul' a b := by
      apply End.ext
      change j ≫ (ρ (a * b)).asHom ≫ q = (j ≫ (ρ b).asHom ≫ q) ≫ j ≫ (ρ a).asHom ≫ q
      rw [← Category.assoc (j ≫ (ρ b).asHom ≫ q), h₁, map_mul, End.mul_asHom, Category.assoc, Category.assoc] }
  have : Nontrivial (End Y) := by
    apply nontrivial_of_ne (1 : End Y) 0
    intro H
    have hz : 𝟙 Y = 0 := congrArg End.asHom H
    apply he
    apply End.ext
    rw [← hq, ← Category.id_comp j, hz, Limits.zero_comp, Limits.comp_zero]; rfl
  refine ⟨τ.toRatAlgHom, τ.injective, fun _ => rfl, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩ b
    exact (Commute.all b a).map τ.toRatAlgHom
  intro hf
  let F : End X := End.of (q ≫ f.asHom ≫ j)
  have hF (a : M) : Commute (ρ a) F := by
    have hfa : f.asHom ≫ (j ≫ (ρ a).asHom ≫ q) = (j ≫ (ρ a).asHom ≫ q) ≫ f.asHom :=
      congrArg End.asHom (hf a).eq
    apply End.ext
    change (q ≫ f.asHom ≫ j) ≫ (ρ a).asHom = (ρ a).asHom ≫ q ≫ f.asHom ≫ j
    rw [Category.assoc, Category.assoc, ← h₁, ← Category.assoc f.asHom, hfa,
      ← Category.assoc, ← Category.assoc, h₂, Category.assoc, Category.assoc]
  obtain ⟨a, ha⟩ := hcorner F hF
  have ht := congrArg (fun z : End X => j ≫ z.asHom ≫ q) ha
  change j ≫ (e.asHom ≫ (q ≫ f.asHom ≫ j) ≫ e.asHom) ≫ q =
    j ≫ (e.asHom ≫ (ρ a).asHom) ≫ q at ht
  simp only [← hq, Category.assoc, Category.comp_id, hj,
    reassoc_of% hj] at ht
  exact ⟨a, End.ext ht.symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem virtualScalarCommutant {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End0 X.abelian)
    (g : M) : VirtualScalarCommutantStatement X ρ g := by
  intro hg hsplit
  obtain ⟨m, u, hm, hu⟩ := hsplit
  obtain ⟨e, he, hne, hc, hcorner⟩ := matrix_corner ρ u hm hu
  obtain ⟨Y, q, j, hq, hj, hjF, _⟩ := virtualIdempotent X e he (hg ▸ hc g)
  obtain ⟨τ, hinj, hτ, hcomm⟩ := restrict_field ρ q j hj e hne hq hc hcorner
  refine ⟨Y, τ, hinj, End.ext ?_, hcomm⟩
  rw [hτ, hg, ← Category.assoc, hjF, Category.assoc, hj, Category.comp_id]

end Langlands.Shimura.PEL.KottwitzPointCount
