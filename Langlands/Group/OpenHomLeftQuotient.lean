import Langlands.Group.LeftQuotient

/-! # Left quotients of continuous open homomorphisms -/

noncomputable section

namespace Langlands.QuotientIntegration

open Topology

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- An open continuous homomorphism meeting every left coset of `Δ` identifies
the quotient by `Δ` with the quotient by its full preimage. -/
def leftQuotientHomeomorphOfOpenHom (f : G →* D) (Γ : Subgroup G) (Δ : Subgroup D)
    (hΓ : Γ = Δ.comap f) (hf : Continuous f) (hopen : IsOpenMap f)
    (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ) :
    LeftQuotient Γ ≃ₜ LeftQuotient Δ := by
  have hrel (x y : G) : QuotientGroup.rightRel Γ x y ↔
      QuotientGroup.rightRel Δ (f x) (f y) := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hΓ]
    simp only [Subgroup.mem_comap, map_mul, map_inv]
  let F : LeftQuotient Γ → LeftQuotient Δ :=
    Quotient.map f (fun x y h => (hrel x y).mp h)
  have hF : F ∘ leftQuotientMap Γ = leftQuotientMap Δ ∘ f := rfl
  have hinj : Function.Injective F := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y h => Quotient.sound ((hrel x y).mpr ?_))
    exact Quotient.exact h
  have hsurj : Function.Surjective F := by
    intro b
    induction b using Quotient.inductionOn with
    | h y =>
      obtain ⟨x, hx⟩ := hcover y
      exact ⟨leftQuotientMap Γ x, Quotient.sound (QuotientGroup.rightRel_apply.mpr hx)⟩
  have hq := leftQuotient_isOpenQuotientMap Γ
  have hq' := leftQuotient_isOpenQuotientMap Δ
  refine (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (hq.isQuotientMap.continuous_iff.mpr (hF ▸ hq'.continuous.comp hf)) ?_
  intro S hS
  have h := (hq'.isOpenMap.comp hopen) ((leftQuotientMap Γ) ⁻¹' S)
    (hq.continuous.isOpen_preimage _ hS)
  rw [← hF, Set.image_comp, Set.image_preimage_eq _ hq.surjective] at h
  exact h

@[simp] theorem leftQuotientHomeomorphOfOpenHom_mk
    (f : G →* D) (Γ : Subgroup G) (Δ : Subgroup D)
    (hΓ : Γ = Δ.comap f) (hf : Continuous f) (hopen : IsOpenMap f)
    (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ) (x : G) :
    leftQuotientHomeomorphOfOpenHom f Γ Δ hΓ hf hopen hcover (leftQuotientMap Γ x) =
      leftQuotientMap Δ (f x) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup D] in
/-- The kernel is open in the preimage of a discrete subgroup of the target. -/
theorem isOpenEmbedding_kerInComap (f : G →* D) (Δ : Subgroup D)
    (hf : Continuous f) [DiscreteTopology Δ] :
    IsOpenEmbedding (f.ker.inclusion (f.ker_le_comap Δ) : f.ker → Δ.comap f) := by
  apply IsOpenEmbedding.inclusion (f.ker_le_comap Δ)
  let fΔ : Δ.comap f → Δ := fun x => ⟨f x, x.property⟩
  have hcontinuous : Continuous fΔ := (hf.comp continuous_subtype_val).subtype_mk _
  have hpreimage : (Subtype.val : Δ.comap f → G) ⁻¹' (f.ker : Set G) =
      fΔ ⁻¹' ({1} : Set Δ) := by
    ext x
    change f (x : G) = 1 ↔ fΔ x = 1
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  have hopen : IsOpen (fΔ ⁻¹' ({1} : Set Δ)) := (isOpen_discrete _).preimage hcontinuous
  exact hpreimage.symm ▸ hopen

/-- If the elements of `Δ` attained by `f` come from `Γ`, the quotient of
`H = f⁻¹(Δ)` by `Γ ∩ H` identifies with the quotient of the kernel by `Γ ∩ ker f`.
Each intersection is viewed as a subgroup of the corresponding ambient group. -/
def leftQuotientKerHomeomorph (f : G →* D) (Δ : Subgroup D) (Γ : Subgroup G)
    (hf : Continuous f) [DiscreteTopology Δ]
    (hlift : ∀ y : Δ.comap f, ∃ x : Γ, f x = f y) :
    LeftQuotient (Γ.subgroupOf f.ker) ≃ₜ LeftQuotient (Γ.subgroupOf (Δ.comap f)) := by
  let j := f.ker.inclusion (f.ker_le_comap Δ)
  have hj := isOpenEmbedding_kerInComap f Δ hf
  refine leftQuotientHomeomorphOfOpenHom j _ _ rfl hj.continuous hj.isOpenMap ?_
  intro y
  obtain ⟨z, hz⟩ := hlift y
  let x : f.ker := ⟨(z : G)⁻¹ * y, by simp only [MonoidHom.mem_ker, map_mul, map_inv, hz,
    inv_mul_cancel]⟩
  refine ⟨x, ?_⟩
  change (y : G) * ((z : G)⁻¹ * y)⁻¹ ∈ Γ
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using z.property

omit [IsTopologicalGroup D] in
@[simp] theorem leftQuotientKerHomeomorph_mk (f : G →* D) (Δ : Subgroup D) (Γ : Subgroup G)
    (hf : Continuous f) [DiscreteTopology Δ]
    (hlift : ∀ y : Δ.comap f, ∃ x : Γ, f x = f y) (x : f.ker) :
    leftQuotientKerHomeomorph f Δ Γ hf hlift (leftQuotientMap (Γ.subgroupOf f.ker) x) =
      leftQuotientMap (Γ.subgroupOf (Δ.comap f)) (f.ker.inclusion (f.ker_le_comap Δ) x) := rfl

end Langlands.QuotientIntegration
