import Langlands.Endoscopy.Cover.SectionProduct

/-! # Factor sets and coordinate changes for a corrected section

Proof of `SectionProductStatement`: the extension calculation in Kaletha,
*Covers of reductive groups and functoriality*, §3.1, (3.1.2)–(3.1.4).
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

universe u v w

namespace SectionProduct

variable {Γ H E : Type*} [Group Γ] [Group H] [Group E]
  {S : GroupExtension H E Γ} {s p : S.Section} {θ : Γ →* MulAut H}

theorem realize_mk (p : S.Section) (h : H) (σ : Γ) :
    realize p ⟨h, σ⟩ = S.inl h * p σ := rfl

theorem section_mul (p : S.Section) (σ τ : Γ) :
    p σ * p τ = S.inl (factor p σ τ) * p (σ * τ) := by
  have h := (coordinates p).apply_symm_apply (p σ * p τ)
  change S.inl (factor p σ τ) * p (S.rightHom (p σ * p τ)) = p σ * p τ at h
  rw [map_mul, p.rightHom_section, p.rightHom_section] at h
  exact h.symm

private theorem central_of_trivial {h : H} (hh : S.conjAct (S.inl h) = 1) :
    h ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro k
  have he := S.inl_conjAct_comm (e := S.inl h) (n := k)
  rw [hh] at he
  apply S.inl_injective
  rw [map_mul, map_mul]
  exact (eq_mul_inv_iff_mul_eq.mp he)

theorem central (hp : ∀ σ, S.conjAct (p σ) = θ σ) (σ τ : Γ) :
    factor p σ τ ∈ Subgroup.center H := by
  apply central_of_trivial (S := S)
  have he := congrArg S.conjAct (section_mul p σ τ)
  rw [map_mul, map_mul, hp, hp, hp, ← map_mul θ] at he
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

private theorem move (hp : ∀ σ, S.conjAct (p σ) = θ σ) (σ : Γ) (k : H) :
    p σ * S.inl k = S.inl (θ σ k) * p σ := by
  rw [← hp, S.inl_conjAct_comm, inv_mul_cancel_right]

private theorem product (hp : ∀ σ, S.conjAct (p σ) = θ σ) (h k : H) (σ τ : Γ) :
    S.inl h * p σ * (S.inl k * p τ) =
      S.inl (h * θ σ k * factor p σ τ) * p (σ * τ) := by
  rw [mul_assoc, ← mul_assoc (p σ), move hp, mul_assoc (S.inl (θ σ k)),
    section_mul p σ τ, map_mul S.inl, map_mul S.inl]
  simp only [mul_assoc]

theorem mul_mk (hp : ∀ σ, S.conjAct (p σ) = θ σ) (h k : H) (σ τ : Γ) :
    mk (s := p) h σ * mk (s := p) k τ = mk (h * θ σ k * factor p σ τ) (σ * τ) := by
  apply (realize p).injective
  rw [map_mul, realize_mk, realize_mk, realize_mk, product hp]

theorem cocycle (hp : ∀ σ, S.conjAct (p σ) = θ σ) (σ τ υ : Γ) :
    factor p σ τ * factor p (σ * τ) υ = θ σ (factor p τ υ) * factor p σ (τ * υ) := by
  have he := mul_assoc (mk (s := p) 1 σ) (mk (s := p) 1 τ) (mk (s := p) 1 υ)
  simp only [mul_mk hp, map_one, one_mul, mul_one] at he
  exact congrArg SectionProduct.left he

theorem centralModel (hp : ∀ σ, S.conjAct (p σ) = θ σ) : IsCentralModel p θ :=
  ⟨central hp, cocycle hp, mul_mk hp⟩

private theorem undo (s : S.Section) (x : Γ → H) (σ : Γ) :
    s σ = S.inl (x σ) * correctSection s x σ := by
  change s σ = S.inl (x σ) * (S.inl (x σ)⁻¹ * s σ)
  rw [map_inv, mul_inv_cancel_left]

/-- The corrected factor is the original factor times the inverse coboundary. -/
theorem factor_corrected {x : Γ → H} (hp : ∀ σ, S.conjAct (correctSection s x σ) = θ σ)
    (σ τ : Γ) : factor (correctSection s x) σ τ =
      factor s σ τ * (x σ * θ σ (x τ) * (x (σ * τ))⁻¹)⁻¹ := by
  let p := correctSection s x
  have he := section_mul s σ τ
  rw [undo s x σ, undo s x τ, undo s x (σ * τ), product hp,
    ← mul_assoc (S.inl (factor s σ τ)), ← map_mul] at he
  have ht : x σ * θ σ (x τ) * factor p σ τ = factor s σ τ * x (σ * τ) :=
    S.inl_injective (mul_right_cancel he)
  rw [Subgroup.mem_center_iff.mp (central hp σ τ) _] at ht
  rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, ht, mul_inv_cancel_right]

private theorem compare_sections (s : S.Section) (x y : Γ → H) (σ : Γ) :
    correctSection s x σ = S.inl ((x σ)⁻¹ * y σ) * correctSection s y σ := by
  change S.inl (x σ)⁻¹ * s σ = S.inl _ * (S.inl (y σ)⁻¹ * s σ)
  rw [map_mul, map_inv S.inl (y σ), mul_assoc, mul_inv_cancel_left]

theorem change_central {x y : Γ → H} (hp : ∀ σ, S.conjAct (correctSection s x σ) = θ σ)
    (hq : ∀ σ, S.conjAct (correctSection s y σ) = θ σ) (σ : Γ) :
    (x σ)⁻¹ * y σ ∈ Subgroup.center H := by
  apply central_of_trivial (S := S)
  have he := congrArg S.conjAct (compare_sections s x y σ)
  rw [map_mul, hp, hq] at he
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

theorem change (s : S.Section) (x y : Γ → H) :
    ∃ e : SectionProduct (correctSection s x) ≃* SectionProduct (correctSection s y),
      (∀ h σ, e ⟨h, σ⟩ = ⟨h * (x σ)⁻¹ * y σ, σ⟩) ∧
      ∀ a, realize (correctSection s y) (e a) = realize (correctSection s x) a := by
  let p := correctSection s x
  let q := correctSection s y
  let e := (realize p).trans (realize q).symm
  have he (a) : realize q (e a) = realize p a := (realize q).apply_symm_apply _
  refine ⟨e, ?_, he⟩
  intro h σ
  apply (realize q).injective
  rw [he, realize_mk, realize_mk]
  change S.inl h * correctSection s x σ = _
  rw [compare_sections s x y, ← mul_assoc, ← map_mul, ← mul_assoc]

end SectionProduct

open SectionProduct

theorem sectionProduct : SectionProductStatement.{u, v, w} := by
  constructor
  · intro Γ H E _ _ _ S s x θ p hp
    exact ⟨centralModel hp, factor_corrected hp,
      fun y hq => ⟨change_central hp hq, change s x y⟩⟩
  · intro W _ _ L D n hn x p
    let ξ := (Subgroup.inclusion D.le).comp (realize p).toMonoidHom
    refine ⟨ξ, ?_, ?_, ?_⟩
    · intro a b he
      apply (realize p).injective
      exact Subtype.ext (congrArg (fun z : L.group => z.val) he)
    · apply Subgroup.ext
      intro g
      constructor
      · rintro ⟨a, rfl⟩
        exact (realize p a).property
      · intro hg
        obtain ⟨a, ha⟩ := (realize p).surjective ⟨g, hg⟩
        exact ⟨a, congrArg Subtype.val ha⟩
    · intro h σ
      change ((h.val * ((x σ).val⁻¹ * n σ)), (1 : W) * (1 * σ)) = _
      rw [mul_assoc, one_mul, one_mul]

end Langlands.Endoscopy.Cover
