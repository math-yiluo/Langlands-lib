import Langlands.Stabilization.Local.WeightedCharacters.DescentFibre
import Langlands.Stabilization.Local.WeightedCharacters.MaximalWeightProof

/-! # Counting complementary Levi translates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted

universe u

private lemma projection_surjective {T : Type} [CommGroup T] {B C : Subgroup T}
    (h : B ⊔ C = ⊤) : Function.Surjective (descentProjection B C) := by
  rintro ⟨x, y⟩
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨v, hv, w, hw, hmul⟩ := Subgroup.mem_sup.mp
    (show b⁻¹ * c ∈ B ⊔ C by rw [h]; exact Subgroup.mem_top _)
  refine ⟨b * v, Prod.ext (QuotientGroup.mk_mul_of_mem b hv) ?_⟩
  change (QuotientGroup.mk (b * v) : T ⧸ C) = QuotientGroup.mk c
  rw [← QuotientGroup.mk_mul_of_mem (b * v) hw, mul_assoc, hmul, mul_inv_cancel_left]

private lemma covers_index {Z : Type} [CommGroup Z] {D T I : Subgroup Z}
    (h : D ⊔ T = ⊤) (hle : D ≤ I) : D.relIndex (T ⊓ I) = D.relIndex I := by
  rw [← Subgroup.relIndex_sup_left, ← sup_inf_assoc_of_le T hle, h, top_inf_eq]

private lemma pair_index {T : Type} [CommGroup T] {B C F H : Subgroup T}
    (h : B ⊔ C = ⊤) (hb : B ≤ F) (hc : C ≤ H) :
    (B ⊓ C).relIndex (F ⊓ H) = B.relIndex F * C.relIndex H := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_left_comm C F H, inf_of_le_left hc,
    inf_comm F C, covers_index h hb, covers_index ((sup_comm C F).trans (top_unique (h.ge.trans (sup_le_sup hb le_rfl)))) hc]

private lemma centre_indices {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {A B C : Subgroup T} {D F H : Subgroup Z}
    (h : B ⊔ C = ⊤) (ha : A ≤ B ⊓ C) (hb : B ≤ F.subgroupOf T) (hc : C ≤ H.subgroupOf T)
    (hD : A ≤ D.subgroupOf T) (hle : D ≤ F ⊓ H) (hprod : D ⊔ T = ⊤) :
    A.relIndex (D.subgroupOf T) * D.relIndex (F ⊓ H) =
      A.relIndex (B ⊓ C) * (B.relIndex (F.subgroupOf T) * C.relIndex (H.subgroupOf T)) := by
  have hd : (D.subgroupOf T).relIndex ((F ⊓ H).subgroupOf T) = D.relIndex (F ⊓ H) := by
    rw [← Subgroup.inf_subgroupOf_left (F ⊓ H) T,
      Subgroup.relIndex_subgroupOf inf_le_left, covers_index hprod hle]
  have h1 : D.subgroupOf T ≤ (F ⊓ H).subgroupOf T := fun _ hx => hle hx
  have h2 : B ⊓ C ≤ F.subgroupOf T ⊓ H.subgroupOf T := inf_le_inf hb hc
  rw [← hd, Subgroup.relIndex_mul_relIndex _ _ _ hD h1, ← pair_index h hb hc,
    Subgroup.relIndex_mul_relIndex _ _ _ ha h2]
  rfl

private lemma scale_product {n m r i j : ℕ} {d : ℝ} {f g : ℂ}
    (h : n * m = r * (i * j)) :
    (n : ℂ)⁻¹ * (((d / (m : ℝ) : ℝ) : ℂ) * f * g) =
      (r : ℂ)⁻¹ * ((d : ℂ) * ((i : ℂ)⁻¹ * f) * ((j : ℂ)⁻¹ * g)) := by
  have hc : (n : ℂ) * m = (r : ℂ) * (i * (j : ℂ)) := by exact_mod_cast h
  push_cast
  calc
    _ = ((n : ℂ) * m)⁻¹ * (d * f * g) := by rw [mul_inv, div_eq_mul_inv]; ring
    _ = _ := by rw [hc, mul_inv, mul_inv]; ring

/-- The endoscopic sum of a stable descent product splits into the product of
endoscopic sums with the ordinary descent coefficient. -/
theorem descentFibre : DescentFibreStatement.{u} := by
  intro Z _ T A B C hBC p h hfin q
  have hp : Function.Surjective p := projection_surjective hBC
  have hk : p.ker = B ⊓ C := by
    unfold p descentProjection
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  refine ⟨hp, hk, fun _ => rfl, ?_⟩
  intro X Y
  obtain ⟨U, hU, hcard, hsum⟩ := weightClass_fibres p hp h (by rwa [hk]) (X ×ˢ Y)
  have hmem (t) : t ∈ U ↔ (q t).1 ∈ X ∧ (q t).2 ∈ Y := (hU t).trans Finset.mem_product
  refine ⟨U, hmem, by rw [hcard, hk, Finset.card_product], ?_⟩
  intro D F H hb hc hD
  have hi (t) (ht : t ∈ U) := centre_indices hBC (show A ≤ B ⊓ C by rwa [← hk])
    (hb _ ((hmem t).mp ht).1) (hc _ ((hmem t).mp ht).2)
    (hD t ht).1 (hD t ht).2.1 (hD t ht).2.2
  refine ⟨hi, ?_⟩
  intro E _ _ _ aG aM aL aR hcomp f g
  let d := descentD aG aM aL aR
  let w : (T ⧸ B) × (T ⧸ C) → ℂ := fun z =>
    (d : ℂ) * ((B.relIndex ((F z.1).subgroupOf T) : ℂ)⁻¹ * f z.1) *
      ((C.relIndex ((H z.2).subgroupOf T) : ℂ)⁻¹ * g z.2)
  have heq : ∑ z ∈ X ×ˢ Y, w z = (d : ℂ) * sumTranslates B X F f * sumTranslates C Y H g := by
    unfold sumTranslates w
    rw [Finset.sum_product, Finset.mul_sum X, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum Y]
  rw [← heq, hsum, hk, Finset.univ_eq_attach,
    Finset.sum_attach U (fun t => (A.relIndex (B ⊓ C) : ℂ)⁻¹ * w (weightClass p h t))]
  unfold sumTranslates
  apply Finset.sum_congr rfl
  intro t ht
  simp only [descentE, ite_eq_left hcomp]
  exact scale_product (hi t ht)

end Langlands.Stabilization.Local.WeightedCharacters
