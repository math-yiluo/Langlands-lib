import Langlands.Covering.KazhdanPatterson.CentralProductSpecialPair

/-! # Restricting special pairs and central products to subgroups

An isomorphism `ι : H₁ ≃* H₂` that matches membership in
subgroups `K₁ ≤ G₁` and `K₂ ≤ G₂` restricts to an isomorphism `H₁ ∩ K₁ ≃* H₂ ∩ K₂`. A central
product presentation `∏ᵢ Gᵢ → E` restricts to a central product presentation of the image of
`∏ᵢ Kᵢ` by the `Kᵢ`, when every `Kᵢ` contains the coefficients of `Gᵢ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uG₁ uG₂ uA uE

section Isomorphism

variable {G₁ : Type uG₁} {G₂ : Type uG₂} [Group G₁] [Group G₂] {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂}
  (ι : H₁ ≃* H₂) (hK : ∀ x : H₁, (x : G₁) ∈ K₁ ↔ ((ι x : H₂) : G₂) ∈ K₂)

/-- An isomorphism `ι : H₁ ≃* H₂` that matches membership in `K₁` and `K₂` restricts to an
isomorphism between `H₁ ∩ K₁` and `H₂ ∩ K₂`, as subgroups of `K₁` and `K₂`. -/
def subgroupOfMulEquiv : H₁.subgroupOf K₁ ≃* H₂.subgroupOf K₂ where
  toFun x := ⟨⟨ι ⟨x.1, x.2⟩, (hK _).mp x.1.2⟩, (ι ⟨x.1, x.2⟩).2⟩
  invFun y := ⟨⟨ι.symm ⟨y.1, y.2⟩, (hK _).mpr (by simp)⟩, (ι.symm ⟨y.1, y.2⟩).2⟩
  left_inv x := by
    ext
    change ((ι.symm (ι ⟨x.1, x.2⟩) : H₁) : G₁) = _
    rw [MulEquiv.symm_apply_apply]
  right_inv y := by
    ext
    change ((ι (ι.symm ⟨y.1, y.2⟩) : H₂) : G₂) = _
    rw [MulEquiv.apply_symm_apply]
  map_mul' x y := by
    ext
    change ((ι (⟨x.1, x.2⟩ * ⟨y.1, y.2⟩) : H₂) : G₂) =
      ((ι ⟨x.1, x.2⟩ : H₂) : G₂) * ((ι ⟨y.1, y.2⟩ : H₂) : G₂)
    rw [map_mul, Subgroup.coe_mul]

@[simp]
theorem coe_subgroupOfMulEquiv (x : H₁.subgroupOf K₁) :
    ((subgroupOfMulEquiv ι hK x : K₂) : G₂) = ((ι ⟨x.1, x.2⟩ : H₂) : G₂) := rfl

/-- The restricted isomorphism matches membership in subgroups `N₁ ≤ G₁`, `N₂ ≤ G₂` whenever
`ι` does. -/
theorem mem_subgroupOf_subgroupOfMulEquiv_iff {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    (hN : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂) (x : H₁.subgroupOf K₁) :
    (x : K₁) ∈ N₁.subgroupOf K₁ ↔ (subgroupOfMulEquiv ι hK x : K₂) ∈ N₂.subgroupOf K₂ :=
  hN ⟨x.1, x.2⟩

end Isomorphism

namespace CentralProductPresentation

variable {k : ℕ} {A : Type uA} [CommGroup A] {G : Fin k → Type uG} [∀ i, Group (G i)]
  {E : Type uE} [Group E] {ι : ∀ i, A →* G i} {j : A →* E} (p : CentralProductPresentation ι j)
  (K : ∀ i, Subgroup (G i)) (hK : ∀ i, (ι i).range ≤ K i) (E' : Subgroup E)
  (hE : p.image K = E')

/-- The map from `∏ᵢ Kᵢ` to a subgroup `E'` of `E` equal to the image of `∏ᵢ Kᵢ`, induced by the
projection. -/
def restrictProjection : (∀ i, K i) →* E' where
  toFun x := ⟨p.projection fun i => x i, hE ▸ p.projection_mem_image fun i => (x i).2⟩
  map_one' := Subtype.ext (by simp only [OneMemClass.coe_one]; exact map_one p.projection)
  map_mul' x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul]
    exact map_mul p.projection (fun i => (x i : G i)) fun i => (y i : G i))

@[simp]
theorem coe_restrictProjection (x : ∀ i, K i) :
    (p.restrictProjection K E' hE x : E) = p.projection fun i => x i := rfl

/-- A central product presentation restricts to the subgroups `Kᵢ` of the factors containing their
coefficients: the image of `∏ᵢ Kᵢ` is the central product of the `Kᵢ`. -/
def restrict :
    CentralProductPresentation (fun i => (ι i).codRestrict (K i) fun a => hK i ⟨a, rfl⟩)
      (j.codRestrict E' fun a => hE ▸ p.coefficient_mem_image hK a) where
  projection := p.restrictProjection K E' hE
  surjective y := by
    obtain ⟨x, hx, hxy⟩ : (y : E) ∈ p.image K := hE ▸ y.2
    exact ⟨fun i => ⟨x i, hx i (Set.mem_univ i)⟩, Subtype.ext hxy⟩
  project_coefficients a := Subtype.ext (p.project_coefficients a)
  kernel_coefficients x hx := by
    have hx' : p.projection (fun i => (x i : G i)) = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    obtain ⟨a, ha, hxa⟩ := p.kernel_coefficients _ (MonoidHom.mem_ker.mpr hx')
    exact ⟨a, ha, funext fun i => Subtype.ext (congrFun hxa i)⟩

end CentralProductPresentation

end Langlands.KazhdanPatterson
