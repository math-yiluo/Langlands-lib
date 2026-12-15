import Langlands.Endoscopy.EmbeddingVariationStatement

/-! # Variation of L-embeddings by a central cocycle -/

open SemidirectProduct

namespace Langlands.Endoscopy

universe u v w

private theorem commute_image_center {G : Type*} [Group G] (f : MulAut G)
    (z : Subgroup.center G) (b : G) : Commute b (f z) := by
  obtain ⟨c, rfl⟩ := f.surjective b
  exact (show Commute c (z : G) from Subgroup.mem_center_iff.mp z.property c).map f

private theorem variation_coboundary {G : Type*} [Group G] (f θ : MulAut G)
    (x y : Subgroup.center G) (a b : G)
    (hx : θ b = (x : G) * b * f (x : G)⁻¹)
    (hy : θ (a * b) = (y : G) * (a * b) * f (y : G)⁻¹) :
    a⁻¹ * θ a = ((x * y⁻¹ : Subgroup.center G) : G)⁻¹ * f (x * y⁻¹ : Subgroup.center G) := by
  have cx : Commute b (f (x : G)⁻¹) := by
    rw [map_inv]
    exact (commute_image_center f x b).inv_right
  have cy : Commute b (f (y : G)⁻¹) := by
    rw [map_inv]
    exact (commute_image_center f y b).inv_right
  have ya : Commute a (y : G) := Subgroup.mem_center_iff.mp y.property a
  rw [map_mul, hx, cx.right_comm, ← ya.left_comm, ← mul_assoc a (y : G),
    cy.right_comm, ← mul_assoc, mul_left_inj] at hy
  have xcomm : Commute (x : G)⁻¹ (f x * f (y : G)⁻¹) :=
    (show Commute _ (x : G) from Subgroup.mem_center_iff.mp x.property _).symm.inv_left
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul, mul_assoc,
    xcomm.eq, map_inv, (commute_image_center f y (f x)).inv_right.eq,
    inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq,
    ← mul_inv_eq_iff_eq_mul]
  simpa only [map_inv, mul_assoc] using hy

/-- The ratio on the Weil section extends to the full comparison and has fixed class. -/
theorem embeddingVariation : EmbeddingVariationStatement.{u,v,w} := by
  intro H G W _ _ _ _ _ _ _ h g θ _ ξ ξ' hξ hξ' agree central conj
  let a : W → G := fun σ => (ξ' (inr σ)).left * (ξ (inr σ)).left⁻¹
  have section_eq (σ : W) : ξ' (inr σ) = inl (a σ) * ξ (inr σ) := by
    ext <;> simp [a, hξ, hξ']
  -- The ratio is constant on each fibre, since the maps agree on the kernel.
  have compare (p : H ⋊[h] W) : ξ' p = inl (a p.right) * ξ p := by
    let q := (inr p.right : H ⋊[h] W)
    have hk : q⁻¹ * p = inl (q⁻¹ * p).left := by
      refine SemidirectProduct.ext rfl ?_
      simp [q]
    have he : ξ' (q⁻¹ * p) = ξ (q⁻¹ * p) := by rw [hk, agree]
    calc
      ξ' p = ξ' q * ξ' (q⁻¹ * p) := by rw [← map_mul, mul_inv_cancel_left]
      _ = inl (a p.right) * ξ p := by
        rw [he, show ξ' q = inl (a p.right) * ξ q from section_eq _, mul_assoc,
          ← map_mul, mul_inv_cancel_left]
  have ha (σ : W) : a σ ∈ Subgroup.center G := by
    rw [← central, Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    have e := compare (inl t * inr σ)
    rw [map_mul, agree, section_eq, mul_right, right_inl, right_inr, one_mul, map_mul ξ,
      ← mul_assoc, ← mul_assoc, mul_left_inj] at e
    simpa only [mul_left, hξ, right_inl, left_inl, map_one, MulAut.one_apply] using
      congrArg SemidirectProduct.left e
  let α : W → Subgroup.center G := fun σ => ⟨a σ, ha σ⟩
  refine ⟨α, ⟨?_, ?_, compare, ?_⟩, ?_⟩
  · have hs : Continuous (inr (φ := h) : W → H ⋊[h] W) :=
      (homeomorphProd h).symm.continuous.comp
        ((continuous_const (y := (1 : H))).prodMk continuous_id)
    exact (((continuous_left g).comp (ξ'.continuous.comp hs)).mul
      ((continuous_left g).comp (ξ.continuous.comp hs)).inv).subtype_mk ha
  · intro σ τ
    have e := section_eq (σ * τ)
    rw [map_mul, map_mul, section_eq σ, section_eq τ, map_mul ξ] at e
    have l := congrArg SemidirectProduct.left e
    simp only [mul_left, right_inl, left_inl, map_one, MulAut.one_apply,
      hξ, right_inr, map_mul, mul_assoc] at l
    rw [(commute_image_center (g σ) (α τ) (ξ (inr σ)).left).left_comm] at l
    exact (mul_right_cancel (by simpa only [mul_assoc] using l.symm :
      a (σ * τ) * ((ξ (inr σ)).left * g σ (ξ (inr τ)).left) =
      a σ * g σ (a τ) * ((ξ (inr σ)).left * g σ (ξ (inr τ)).left)))
  · obtain ⟨x, hx⟩ := conj ξ (by simp)
    obtain ⟨y, hy⟩ := conj ξ' (by simp)
    refine ⟨x * y⁻¹, fun σ => variation_coboundary (g σ) θ x y (a σ)
      (ξ (inr σ)).left (hx (inr σ)) ?_⟩
    simpa only [section_eq, mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
      right_inr] using hy (inr σ)
  · intro β hβ
    funext σ
    apply Subtype.ext
    apply inl_injective (φ := g)
    exact mul_right_cancel ((hβ.2.2.1 (inr σ)).symm.trans (section_eq σ))

end Langlands.Endoscopy
