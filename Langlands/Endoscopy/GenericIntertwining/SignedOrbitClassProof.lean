import Langlands.Endoscopy.GenericIntertwining.SignedOrbitClass
import Langlands.Weil.Representation.TriangularExactClass

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open VirtualRepresentation
open scoped Classical

universe i u v

namespace SignedOrbit

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type i}
  {A : FiniteRepresentation.{0,u,v} ℂ G} {η : G →ₜ* ℂˣ} {σ : ι → ι}
  {s : ι → Bool} {b : Module.Basis ι ℂ A} {c : ι → ℂ}

private theorem sign_sq (s : Bool) : sign s * sign s = 1 := by cases s <;> simp [sign]

private theorem opposite_sign (s : Bool) : sign (!s) = -sign s := by cases s <;> simp [sign]

private def vector (σ : ι → ι) (s : ι → Bool) (b : Module.Basis ι ℂ A) (c : ι → ℂ)
    (j : ι) : A := if σ j = j then b j else b j + (sign (s j) * c j) • b (σ j)

private theorem spans (h : Monomial A η σ s b c) :
    ⊤ ≤ Submodule.span ℂ (Set.range (vector σ s b c)) := by
  let S := Submodule.span ℂ (Set.range (vector σ s b c))
  have hv (j : ι) : vector σ s b c j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change b j ∈ S
  by_cases hj : σ j = j
  · simpa only [vector, ite_eq_left hj] using hv j
  have hk : j ≠ σ j := Ne.symm hj
  have u := S.sub_mem (hv j) (S.smul_mem (sign (s j) * c j) (hv (σ j)))
  have he : sign (s j) * c j * (-sign (s j) * c (σ j)) = -1 := by
    calc
      _ = -(sign (s j) * sign (s j)) * (c j * c (σ j)) := by ring
      _ = -1 := by rw [sign_sq, h.coeff, mul_one]
  simp only [vector, ite_eq_right hj, ite_eq_right hk, h.invol j, h.opposite j hj,
    opposite_sign, smul_add, smul_smul, he, neg_one_smul] at u
  have heq : b j + (sign (s j) * c j) • b (σ j) -
      ((sign (s j) * c j) • b (σ j) + -b j) = (2 : ℂ) • b j := by
    rw [two_smul]; abel
  rw [heq] at u
  simpa using S.smul_mem (2 : ℂ)⁻¹ u

private theorem eigen (h : Monomial A η σ s b c) (hη : η ^ 2 = 1) (g : G) (j : ι) :
    A.representation g (vector σ s b c j) =
      (character η (s j) g : ℂ) • vector σ s b c j := by
  by_cases hg : η g = 1
  · have hχ : character η (s j) g = 1 := by cases e : s j <;> simp [character, hg]
    rw [hχ, Units.val_one, one_smul, vector]
    split <;> simp only [map_add, map_smul, h.action, ite_eq_left hg]
  have hm : (η g : ℂ) = -1 := by
    have he : (η g : ℂ) ^ 2 = 1 := by
      have := congrArg (fun f : G →ₜ* ℂˣ => (f g : ℂ)) hη
      simpa [pow_two] using this
    exact (sq_eq_one_iff.mp he).resolve_left fun e => hg (Units.ext e)
  have hχ : (character η (s j) g : ℂ) = sign (s j) := by
    cases e : s j <;> simp [character, sign, hm]
  rw [hχ, vector]
  split
  next hj => rw [h.action, ite_eq_right hg, h.fixed j hj, hj]
  next hj =>
    rw [map_add, map_smul, h.action, h.action, ite_eq_right hg, ite_eq_right hg,
      h.invol j, smul_add, smul_smul, smul_smul, mul_assoc, h.coeff, mul_one,
      ← mul_assoc, sign_sq, one_mul, add_comm]

theorem class_of_eigenbasis [Fintype ι] (hA : A.IsContinuous) (b : Module.Basis ι ℂ A)
    (χ : ι → G →ₜ* ℂˣ) (h : ∀ g j, A.representation g (b j) = (χ j g : ℂ) • b j) :
    ExactGrothendieckGroup.ofRepresentation
      (fun V : FiniteRepresentation.{0,u,v} ℂ G => V.IsContinuous) ⟨A, hA⟩ =
    ∑ j, ExactGrothendieckGroup.characterClass (χ j) := by
  let e := Fintype.equivFin ι
  let B := b.reindex e
  have he (g : G) (j : Fin (Fintype.card ι)) :
      A.representation g (B j) = (χ (e.symm j) g : ℂ) • B j := by
    simp only [B, Module.Basis.reindex_apply, h]
  rw [FiniteRepresentation.ofRepresentation_eq_sum_characterClass_of_triangular
    A hA B (fun j => χ (e.symm j))]
  · exact Equiv.sum_comp e.symm (fun j => ExactGrothendieckGroup.characterClass (χ j))
  · intro g i j hji
    rw [he, map_smul, Module.Basis.repr_self]
    simp [hji.ne]
  · intro g j
    rw [he, map_smul, Module.Basis.repr_self]
    simp

end SignedOrbit

open SignedOrbit

theorem signedOrbitClass : SignedOrbitClassStatement := by
  intro G _ _ ι _ A hA η hη σ s b c h
  let B := basisOfTopLeSpanOfCardEqFinrank (vector σ s b c) (spans h)
    (Module.finrank_eq_card_basis b).symm
  have heq : ⇑B = vector σ s b c := coe_basisOfTopLeSpanOfCardEqFinrank ..
  exact class_of_eigenbasis hA B (fun j => character η (s j)) fun g j => by
    rw [heq]; exact eigen h hη g j

end Langlands.Endoscopy.GenericIntertwining
