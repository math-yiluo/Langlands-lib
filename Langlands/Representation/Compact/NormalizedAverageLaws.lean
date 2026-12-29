import Langlands.Representation.Compact.NormalizedAverage

/-! # Transport and products of normalized averages -/

namespace Langlands.Compact

universe u v w z t

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type z} [AddCommGroup W] [Module k W]

omit [IsTopologicalGroup H] in
theorem InvertibleProOrder.map {A : Subgroup G} (ha : InvertibleProOrder k A)
    (hac : IsCompact (A : Set G)) (q : G →* H) (hq : Continuous q) :
    InvertibleProOrder k (A.map q) := by
  let := isCompact_iff_compactSpace.mp hac
  exact ha.of_surjective (q.subgroupMap A)
    ((hq.comp continuous_subtype_val).subtype_mk _) (q.subgroupMap_surjective A)

variable (ρ : Representation k G V) (hρ : IsSmooth ρ)
  (A : Subgroup G) (hac : IsCompact (A : Set G)) (ha : InvertibleProOrder k A)
  (B : Subgroup G) (hbc : IsCompact (B : Set G)) (hb : InvertibleProOrder k B)
  (C : Subgroup G) (hcc : IsCompact (C : Set G)) (hc : InvertibleProOrder k C)

/-- The homomorphism need only carry `A` onto `D` and intertwine the actions. -/
theorem normalizedAverage_transport (σ : Representation k H W) (hσ : IsSmooth σ)
    (D : Subgroup H) (hdc : IsCompact (D : Set H)) (hd : InvertibleProOrder k D)
    (q : G →* H) (hq : A.map q = D) (f : V →ₗ[k] W)
    (hf : ∀ g x, f (ρ g x) = σ (q g) (f x)) (x : V) :
    f (normalizedAverage ρ hρ A hac ha x) = normalizedAverage σ hσ D hdc hd (f x) := by
  subst D
  have h := map_normalizedAverage_const ρ hρ A hac ha
    ((normalizedAverage σ hσ (A.map q) hdc hd).comp f) x
    (normalizedAverage σ hσ (A.map q) hdc hd (f x)) (by
      intro g hg
      rw [LinearMap.comp_apply, hf,
        normalizedAverage_apply _ _ _ _ _ (Subgroup.mem_map_of_mem q hg)])
  refine Eq.trans (normalizedAverage_id σ hσ (A.map q) hdc hd ?_).symm h
  rintro _ ⟨g, hg, rfl⟩
  rw [← hf, normalizedAverage_fixed _ _ _ _ _ hg]

theorem normalizedAverage_conj_of_map_eq (g : G)
    (hg : A.map (MulAut.conj g).toMonoidHom = B) (x : V) :
    ρ g (normalizedAverage ρ hρ A hac ha x) = normalizedAverage ρ hρ B hbc hb (ρ g x) := by
  refine normalizedAverage_transport ρ hρ A hac ha ρ hρ B hbc hb _ hg (ρ g) ?_ x
  intro a y
  change ρ g (ρ a y) = ρ (g * a * g⁻¹) (ρ g y)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Conjugation transports both the averaging subgroup and the input. -/
theorem normalizedAverage_conj (g : G) (x : V) :
    ρ g (normalizedAverage ρ hρ A hac ha x) =
      normalizedAverage ρ hρ (A.map (MulAut.conj g).toMonoidHom)
        (hac.image (IsTopologicalGroup.continuous_conj g))
        (ha.map hac _ (IsTopologicalGroup.continuous_conj g)) (ρ g x) :=
  normalizedAverage_conj_of_map_eq ρ hρ A hac ha _ _ _ g rfl x

theorem normalizedAverage_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (A : Set G)) (x : V) :
    ρ g (normalizedAverage ρ hρ A hac ha x) = normalizedAverage ρ hρ A hac ha (ρ g x) :=
  normalizedAverage_conj_of_map_eq ρ hρ A hac ha A hac ha g
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp hg) x

theorem normalizedAverage_of_le (h : B ≤ A) (x : V) :
    normalizedAverage ρ hρ A hac ha (normalizedAverage ρ hρ B hbc hb x) =
      normalizedAverage ρ hρ A hac ha x :=
  map_normalizedAverage_const ρ hρ B hbc hb (normalizedAverage ρ hρ A hac ha) x _
    fun _ hg => normalizedAverage_apply ρ hρ A hac ha (h hg) x

theorem normalizedAverage_of_le' (h : B ≤ A) (x : V) :
    normalizedAverage ρ hρ B hbc hb (normalizedAverage ρ hρ A hac ha x) =
      normalizedAverage ρ hρ A hac ha x :=
  normalizedAverage_id ρ hρ B hbc hb fun _ hg => normalizedAverage_fixed ρ hρ A hac ha (h hg) x

/-- Insert any average supported on the ordered product. -/
theorem normalizedAverage_insert
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : V) :
    normalizedAverage ρ hρ A hac ha
      (normalizedAverage ρ hρ C hcc hc (normalizedAverage ρ hρ B hbc hb x)) =
      normalizedAverage ρ hρ A hac ha (normalizedAverage ρ hρ B hbc hb x) := by
  apply map_normalizedAverage_const
  intro g hg
  obtain ⟨a, h₁, b, h₂, rfl⟩ := h g hg
  rw [map_mul, Module.End.mul_apply, normalizedAverage_fixed _ _ _ _ _ h₂,
    normalizedAverage_apply _ _ _ _ _ h₁]

/-- Successive averages for a product subgroup, without unique factorization. -/
theorem normalizedAverage_product (h₁ : A ≤ C) (h₂ : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : V) :
    normalizedAverage ρ hρ A hac ha (normalizedAverage ρ hρ B hbc hb x) =
      normalizedAverage ρ hρ C hcc hc x := by
  rw [← normalizedAverage_insert ρ hρ A hac ha B hbc hb C hcc hc h x,
    normalizedAverage_of_le ρ hρ C hcc hc B hbc hb h₂,
    normalizedAverage_of_le' ρ hρ C hcc hc A hac ha h₁]

/-- In a factorization `Q = X Y`, the cosets of `Y` form one `X`-orbit. -/
private theorem isUnit_card_of_product {Q : Type*} [Group Q] (X Y : Subgroup Q)
    (hx : IsUnit (Nat.card X : k)) (hy : IsUnit (Nat.card Y : k))
    (h : ∀ q : Q, ∃ x ∈ X, ∃ y ∈ Y, x * y = q) : IsUnit (Nat.card Q : k) := by
  let e : Q ⧸ Y := QuotientGroup.mk (1 : Q)
  have horb : MulAction.orbit X e = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using QuotientGroup.induction_on with
    | _ q =>
      obtain ⟨x, h₁, y, h₂, rfl⟩ := h q
      refine ⟨⟨x, h₁⟩, ?_⟩
      change (QuotientGroup.mk (x * 1) : Q ⧸ Y) = QuotientGroup.mk (x * y)
      rw [mul_one, QuotientGroup.mk_mul_of_mem x h₂]
  have hi : IsUnit (Nat.card (MulAction.orbit X e) : k) := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer X e)]
    exact InvertibleProOrder.isUnit_of_dvd (MulAction.stabilizer X e).index_dvd_card hx
  rw [horb, Nat.card_congr (Equiv.Set.univ _)] at hi
  rw [← Y.index_mul_card, Nat.cast_mul]
  exact hi.mul hy

/-- A subgroup which is the product of two compact subgroups of invertible
pro-order again has invertible pro-order. Neither factor need be normal. -/
theorem InvertibleProOrder.product {A B C : Subgroup G} (hac : IsCompact (A : Set G))
    (ha : InvertibleProOrder k A) (hbc : IsCompact (B : Set G)) (hb : InvertibleProOrder k B)
    (h₁ : A ≤ C) (h₂ : B ≤ C) (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) :
    InvertibleProOrder k C := by
  let := isCompact_iff_compactSpace.mp hac
  let := isCompact_iff_compactSpace.mp hbc
  intro Q _ _ _ _ q hq hs
  let f := q.comp (Subgroup.inclusion h₁)
  let r := q.comp (Subgroup.inclusion h₂)
  have hf : Continuous f := hq.comp (continuous_subtype_val.subtype_mk _)
  have hr : Continuous r := hq.comp (continuous_subtype_val.subtype_mk _)
  apply isUnit_card_of_product f.range r.range
    (ha.isUnit_card_of_surjective f.rangeRestrict (hf.subtype_mk _) f.rangeRestrict_surjective)
    (hb.isUnit_card_of_surjective r.rangeRestrict (hr.subtype_mk _) r.rangeRestrict_surjective)
  intro z
  obtain ⟨g, rfl⟩ := hs z
  obtain ⟨a, h₃, b, h₄, hab⟩ := h g g.property
  refine ⟨f ⟨a, h₃⟩, ⟨_, rfl⟩, r ⟨b, h₄⟩, ⟨_, rfl⟩, ?_⟩
  exact (map_mul q (Subgroup.inclusion h₁ ⟨a, h₃⟩) (Subgroup.inclusion h₂ ⟨b, h₄⟩)).symm.trans
    (congrArg q (Subtype.ext hab))

include hac hbc in
theorem isCompact_product_subgroup (h₁ : A ≤ C) (h₂ : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) : IsCompact (C : Set G) := by
  convert hac.mul hbc using 1
  ext g
  exact ⟨h g, by rintro ⟨a, h₃, b, h₄, rfl⟩; exact C.mul_mem (h₁ h₃) (h₂ h₄)⟩

/-- Average over a product subgroup, with the two factors supplying compactness
and the coefficient hypotheses. -/
noncomputable def normalizedAverageProduct (h₁ : A ≤ C) (h₂ : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) : V →ₗ[k] V :=
  normalizedAverage ρ hρ C (isCompact_product_subgroup A hac B hbc C h₁ h₂ h)
    (InvertibleProOrder.product hac ha hbc hb h₁ h₂ h)

theorem normalizedAverageProduct_eq_comp (h₁ : A ≤ C) (h₂ : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) :
    normalizedAverageProduct ρ hρ A hac ha B hbc hb C h₁ h₂ h =
      (normalizedAverage ρ hρ A hac ha).comp (normalizedAverage ρ hρ B hbc hb) := by
  ext x
  exact (normalizedAverage_product ρ hρ A hac ha B hbc hb C _ _ h₁ h₂ h x).symm

end Langlands.Compact
