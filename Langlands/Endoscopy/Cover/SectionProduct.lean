import Langlands.Endoscopy.Data.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Group.TransferInstance

/-! # The corrected section and the L-embedding in section coordinates

Kaletha, *Covers of reductive groups and functoriality*, (3.1.2)–(3.1.4).
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Data Generic Parameter

universe u v w

section

variable {Γ : Type u} {H : Type v} {E : Type w} [Group Γ] [Group H] [Group E]
  {S : GroupExtension H E Γ}

/-- Left correction of the section by the inverse of a cochain in the dual group. -/
def correctSection (s : S.Section) (x : Γ → H) : S.Section where
  toFun σ := S.inl (x σ)⁻¹ * s σ
  rightInverse_rightHom σ := by simp

/-- Coordinates `h ⊠ σ` for a section of the extension. -/
structure SectionProduct (s : S.Section) where
  left : H
  right : Γ

namespace SectionProduct

variable (s : S.Section)

private theorem decompose (e : E) : ∃ h, S.inl h = e * (s (S.rightHom e))⁻¹ := by
  change e * (s (S.rightHom e))⁻¹ ∈ S.inl.range
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp

/-- The identification of `h ⊠ σ` with `h s(σ)`. -/
def coordinates : SectionProduct s ≃ E where
  toFun p := S.inl p.left * s p.right
  invFun e := ⟨(decompose s e).choose, S.rightHom e⟩
  left_inv := by
    rintro ⟨h, σ⟩
    have he : S.rightHom (S.inl h * s σ) = σ := by simp
    have hl : (decompose s (S.inl h * s σ)).choose = h := by
      apply S.inl_injective
      rw [(decompose s _).choose_spec, he, mul_inv_cancel_right]
    exact congrArg₂ SectionProduct.mk hl he
  right_inv e := by dsimp; rw [(decompose s e).choose_spec, inv_mul_cancel_right]

instance : Group (SectionProduct s) := (coordinates s).group

/-- The section isomorphism. Its group law is identified explicitly below. -/
def realize : SectionProduct s ≃* E := (coordinates s).mulEquiv

/-- Left factor set in the dual group. -/
def factor (σ τ : Γ) : H := ((coordinates s).symm (s σ * s τ)).left

/-- The action and the central cocycle used for the twisted product. -/
def IsCentralModel (θ : Γ →* MulAut H) : Prop :=
  (∀ σ τ, factor s σ τ ∈ Subgroup.center H) ∧
  (∀ σ τ υ, factor s σ τ * factor s (σ * τ) υ =
    θ σ (factor s τ υ) * factor s σ (τ * υ)) ∧
  (∀ h k σ τ, (SectionProduct.mk (s := s) h σ * SectionProduct.mk (s := s) k τ) =
    SectionProduct.mk (h * θ σ k * factor s σ τ) (σ * τ))

end SectionProduct

end

section Matrix

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
  (D : StandardEndoscopicDatum L)

/-- The extension of `W` by `D.dual` inside the given matrix L-group. -/
def datumExtension : GroupExtension D.dual D.group W where
  inl := ((MonoidHom.inl (ComplexGL L.n) W).comp D.dual.subtype).codRestrict D.group
    (fun h => h.property)
  rightHom := (MonoidHom.snd _ _).comp D.group.subtype
  inl_injective := by
    intro h k he
    exact Subtype.ext (congrArg (fun p : D.group => p.val.1) he)
  range_inl_eq_ker_rightHom := by
    apply Subgroup.ext
    rintro ⟨⟨g, σ⟩, hg⟩
    change (∃ h : D.dual, _ = _) ↔ σ = 1
    constructor
    · rintro ⟨h, he⟩
      exact (congrArg (fun p : D.group => p.val.2) he).symm
    · rintro rfl
      exact ⟨⟨g, hg⟩, rfl⟩
  rightHom_surjective := by
    obtain ⟨c, _, hc⟩ := D.split
    exact fun σ => ⟨⟨c σ, (hc σ).1⟩, (hc σ).2⟩

/-- The section determined by the matrix parts of lifts of the Weil elements. -/
def datumSection (n : W → ComplexGL L.untwisted.n) (hn : ∀ σ, (n σ, σ) ∈ D.group) :
    (datumExtension D).Section where
  toFun σ := ⟨(n σ, σ), hn σ⟩
  rightInverse_rightHom _ := rfl

end Matrix

open SectionProduct

/-- Section computation of (3.1.4), including its change of cochain
and the specialization to a standard endoscopic datum. -/
def SectionProductStatement : Prop :=
  (∀ (Γ : Type u) (H : Type v) (E : Type w) [Group Γ] [Group H] [Group E]
    (S : GroupExtension H E Γ) (s : S.Section) (x : Γ → H) (θ : Γ →* MulAut H),
    let p := correctSection s x
    (∀ σ, S.conjAct (p σ) = θ σ) →
    IsCentralModel p θ ∧
    (∀ σ τ, factor p σ τ =
      factor s σ τ * (x σ * θ σ (x τ) * (x (σ * τ))⁻¹)⁻¹) ∧
    (∀ y : Γ → H, let q := correctSection s y
      (∀ σ, S.conjAct (q σ) = θ σ) →
      (∀ σ, (x σ)⁻¹ * y σ ∈ Subgroup.center H) ∧
      ∃ e : SectionProduct p ≃* SectionProduct q,
        (∀ h σ, e ⟨h, σ⟩ = ⟨h * (x σ)⁻¹ * y σ, σ⟩) ∧
        ∀ a, realize q (e a) = realize p a)) ∧
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (L : MatrixLGroup W)
    (D : StandardEndoscopicDatum L) (n : W → ComplexGL L.untwisted.n)
    (hn : ∀ σ, (n σ, σ) ∈ D.group) (x : W → D.dual),
    let p := correctSection (datumSection D n hn) x
    ∃ ξ : SectionProduct p →* L.group, Function.Injective ξ ∧
      (L.group.subtype.comp ξ).range = D.group ∧
      ∀ (h : D.dual) σ, (ξ ⟨h, σ⟩).val =
        (h.val * (x σ).val⁻¹ * n σ, σ)

end Langlands.Endoscopy.Cover
