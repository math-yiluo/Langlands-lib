import Langlands.Endoscopy.Real.OrthogonalSectionStatement

/-! # The standard realization of even orthogonal sections -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

universe u

namespace OrthogonalSection

variable {m : ℕ} {Γ : Type u} [Group Γ] {χ : Γ →* ℤˣ}

/-- The standard representation is injective on each fibre over `Γ`. -/
private theorem standard_eq_iff {x y : dual m ⋊[EvenOrthogonal.twist m χ] Γ}
    (hr : x.right = y.right) :
    standard m χ x = standard m χ y ↔ x = y := by
  refine ⟨fun h => SemidirectProduct.ext (Subtype.ext ?_) hr, congrArg (standard m χ)⟩
  change x.left.val * component m (1 : ℂˣ) (χ x.right) =
    y.left.val * component m (1 : ℂˣ) (χ y.right) at h
  rw [hr] at h
  exact mul_right_cancel h

private theorem section_right (φ : OrthogonalSection m χ) (γ : Γ) : (φ.val γ).right = γ :=
  DFunLike.congr_fun φ.property γ

private theorem toFull_eq (φ : OrthogonalSection m χ) (γ : Γ) :
    φ.toFull γ = assemble m (1 : ℂˣ) ⟨(φ.val γ).left, χ γ⟩ := by
  change assemble m (1 : ℂˣ) ⟨(φ.val γ).left, χ (φ.val γ).right⟩ = _
  rw [section_right]

private theorem lift_image (ρ : OrthogonalImage m χ) :
    ∃ φ : OrthogonalSection m χ, φ.toFull = ρ.val := by
  have lift (γ : Γ) : ∃ x : dual m ⋊[EvenOrthogonal.twist m χ] Γ,
      x.right = γ ∧ standard m χ x = ρ.val γ := by
    obtain ⟨s, hs⟩ := (assemble_bijective m (1 : ℂˣ)).surjective (ρ.val γ)
    have hsign : s.right = χ γ := by
      apply Units.ext
      apply Int.cast_injective (α := ℂ)
      rw [← det_assemble, hs, ρ.property γ]
    refine ⟨⟨s.left, γ⟩, rfl, ?_⟩
    change assemble m (1 : ℂˣ) ⟨s.left, χ γ⟩ = ρ.val γ
    rw [← hsign]
    exact hs
  choose f hr hf using lift
  have hmul (γ δ : Γ) : f (γ * δ) = f γ * f δ := by
    refine (standard_eq_iff ?_).mp ?_
    · rw [SemidirectProduct.mul_right, hr, hr, hr]
    rw [map_mul, hf, hf, hf, map_mul]
  exact ⟨⟨MonoidHom.mk' f hmul, MonoidHom.ext hr⟩, MonoidHom.ext hf⟩

private theorem standard_equiv (m : ℕ) (χ : Γ →* ℤˣ) :
    ∃ e : OrthogonalSection m χ ≃ OrthogonalImage m χ, ∀ φ, (e φ).val = φ.toFull := by
  let f : OrthogonalSection m χ → OrthogonalImage m χ := fun φ =>
    ⟨φ.toFull, fun γ => by rw [toFull_eq, det_assemble]⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro φ ψ he
    apply Subtype.ext
    apply MonoidHom.ext
    intro γ
    apply (standard_eq_iff ((φ.section_right γ).trans (ψ.section_right γ).symm)).mp
    exact DFunLike.congr_fun (congrArg Subtype.val he) γ
  · intro ρ
    obtain ⟨φ, hφ⟩ := lift_image ρ
    exact ⟨φ, Subtype.ext hφ⟩

private theorem transports_iff (φ ψ : OrthogonalSection m χ)
    (s : dual m ⋊[action m (1 : ℂˣ)] ℤˣ) :
    (∀ γ, assemble m (1 : ℂˣ) s * φ.toFull γ = ψ.toFull γ * assemble m (1 : ℂˣ) s) ↔
      φ.Intertwines ψ s.left s.right := by
  unfold Intertwines
  apply forall_congr'
  intro γ
  rw [toFull_eq, toFull_eq, ← map_mul, ← map_mul,
    (assemble_bijective m (1 : ℂˣ)).injective.eq_iff]
  exact ⟨fun h => congrArg SemidirectProduct.left h,
    fun h => SemidirectProduct.ext h (mul_comm s.right (χ γ))⟩

private theorem centralizes_iff {G : Type*} [Group G] (ρ : Γ →* G) (g : G) :
    g ∈ Subgroup.centralizer (Set.range ρ) ↔ ∀ γ, g * ρ γ = ρ γ * g := by
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun _ => eq_comm

private theorem dualCentralizer_eq (φ : OrthogonalSection m χ) :
    φ.dualCentralizer = specialParameterCentralizer φ.toFull := by
  apply SetLike.ext
  intro h
  have hi : standard m χ (SemidirectProduct.inl h) = h.val := by
    change h.val * component m (1 : ℂˣ) (χ 1) = h.val
    rw [map_one, map_one, mul_one]
  rw [dualCentralizer, specialParameterCentralizer, fullParameterCentralizer,
    Subgroup.mem_comap, Subgroup.mem_comap, centralizes_iff, centralizes_iff]
  apply forall_congr'
  intro γ
  have hr : (SemidirectProduct.inl h * φ.val γ).right =
      (φ.val γ * SemidirectProduct.inl h).right := by
    simp
  rw [← standard_eq_iff hr, map_mul, map_mul, hi]
  rfl

private theorem stable_iff (φ : OrthogonalSection m χ) :
    HasStableOrthogonalClass φ.toFull ↔ φ.Stable := by
  unfold HasStableOrthogonalClass Stable
  apply exists_congr
  intro h
  rw [← transports_iff φ φ ⟨h, -1⟩]
  have ha : assemble m (1 : ℂˣ) ⟨h, -1⟩ = h.val * epsilon m (1 : ℂˣ) := by
    change h.val * component m (1 : ℂˣ) (-1) = _
    simp [component]
  rw [ha]
  apply forall_congr'
  intro γ
  rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc, mul_assoc _ h.val]

end OrthogonalSection

/-- Standard realization preserves the transporters of even orthogonal sections,
including centralizers and the condition of stability under the outer action. -/
theorem orthogonalSection : OrthogonalSectionStatement.{u} := by
  intro m Γ _ χ
  refine ⟨OrthogonalSection.standard_equiv m χ, fun φ =>
    ⟨φ.dualCentralizer_eq, φ.transports_iff, ?_, φ.stable_iff⟩⟩
  intro s
  exact (OrthogonalSection.centralizes_iff φ.toFull _).trans (φ.transports_iff φ s)

end Langlands.Endoscopy.Real
