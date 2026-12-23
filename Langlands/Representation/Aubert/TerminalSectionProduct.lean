import Langlands.Representation.Aubert.TerminalSections
import Langlands.Representation.Induction.BinaryProductTensor

/-! # Products of section models for induction–Jacquet terms -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Aubert.SectionModel
open Induction Induction.BinaryTensor

universe uG uH uV uW uX uY uC uD

variable {G : Type uG} {H : Type uH} [Group G] [Group H]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]

section Coinvariants
variable (ρ : Representation ℂ G V) (ρ' : Representation ℂ H W) (U : Subgroup G) (N : Subgroup H)

private def projectPair : Jacquet.Coinvariants (external ρ ρ') (U.prod N) →ₗ[ℂ]
    Jacquet.Coinvariants ρ U ⊗[ℂ] Jacquet.Coinvariants ρ' N :=
  Jacquet.lift _ _ (TensorProduct.map (Jacquet.mk ρ U) (Jacquet.mk ρ' N)) <| by
    intro p
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, external_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Jacquet.mk_apply_subgroup ρ U ⟨p.val.1,p.property.1⟩,
      Jacquet.mk_apply_subgroup ρ' N ⟨p.val.2,p.property.2⟩]

private def liftPair : Jacquet.Coinvariants ρ U ⊗[ℂ] Jacquet.Coinvariants ρ' N →ₗ[ℂ]
    Jacquet.Coinvariants (external ρ ρ') (U.prod N) := by
  let q := Jacquet.mk (external ρ ρ') (U.prod N)
  let f := Jacquet.lift ρ U (TensorProduct.curry q) (by
    intro u
    ext v w
    have h := Jacquet.mk_apply_subgroup (external ρ ρ') (U.prod N)
      ⟨(u.val,1), u.property, N.one_mem⟩ (v ⊗ₜ[ℂ] w)
    rw [external_tmul, map_one, Module.End.one_apply] at h
    exact h)
  let g := Jacquet.lift ρ' N f.flip (by
    intro n
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Jacquet.mk_surjective ρ U x
    have h := Jacquet.mk_apply_subgroup (external ρ ρ') (U.prod N)
      ⟨(1,n.val), U.one_mem, n.property⟩ (v ⊗ₜ[ℂ] w)
    rw [external_tmul, map_one, Module.End.one_apply] at h
    exact h)
  exact TensorProduct.lift g.flip

/-- Ordinary coinvariants by a product subgroup split on the external tensor. -/
def coinvariantsEquiv : Jacquet.Coinvariants (external ρ ρ') (U.prod N) ≃ₗ[ℂ]
    Jacquet.Coinvariants ρ U ⊗[ℂ] Jacquet.Coinvariants ρ' N := by
  refine LinearEquiv.ofLinearMap (projectPair ρ ρ' U N) (liftPair ρ ρ' U N) ?_ ?_
  · apply TensorProduct.ext'
    intro x y
    obtain ⟨v,rfl⟩ := Jacquet.mk_surjective ρ U x
    obtain ⟨w,rfl⟩ := Jacquet.mk_surjective ρ' N y
    rfl
  · apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := Jacquet.mk_surjective (external ρ ρ') (U.prod N) z
    induction t using TensorProduct.inductionOn with
    | tmul v w => rfl
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]

theorem coinvariantsEquiv_mk (v : V) (w : W) :
    coinvariantsEquiv ρ ρ' U N (Jacquet.mk (external ρ ρ') (U.prod N) (v ⊗ₜ[ℂ] w)) =
      Jacquet.mk ρ U v ⊗ₜ[ℂ] Jacquet.mk ρ' N w := rfl

end Coinvariants

variable [TopologicalSpace G] [TopologicalSpace H]
    [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
    {ρ' : Representation ℂ H W} {τ' : Representation ℂ H Y}
    (S : SectionModel.{uG,uV,uX,uC} ρ τ) (T : SectionModel.{uH,uW,uY,uD} ρ' τ')

private def sectionsPair : (external τ τ').Equiv
    (external (smoothInduced S.P S.σ) (smoothInduced T.P T.σ)) where
  toLinearEquiv := TensorProduct.congr S.sections.toLinearEquiv T.sections.toLinearEquiv
  isIntertwining' g := by
    apply TensorProduct.ext'
    intro x y
    change S.sections (τ g.1 x) ⊗ₜ[ℂ] T.sections (τ' g.2 y) =
      smoothInduced S.P S.σ g.1 (S.sections x) ⊗ₜ[ℂ] smoothInduced T.P T.σ g.2 (T.sections y)
    exact congrArg₂ (TensorProduct.tmul ℂ)
      (LinearMap.congr_fun (S.sections.isIntertwining' g.1) x)
      (LinearMap.congr_fun (T.sections.isIntertwining' g.2) y)

variable [WeaklyLocallyCompactSpace G] [WeaklyLocallyCompactSpace H]
    [CompactSpace (LeftQuotient S.P)] [CompactSpace (LeftQuotient T.P)]

/-- The section model of a pair of terms with compact parabolic quotients. -/
def prod : SectionModel (external ρ ρ') (external τ τ') where
  P := S.P.prod T.P
  U := S.U.prod T.U
  C := S.C ⊗[ℂ] T.C
  σ := inducing S.P T.P S.σ T.σ
  quotient := (coinvariantsEquiv ρ ρ' S.U T.U).trans (TensorProduct.congr S.quotient T.quotient)
  covariant p z := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      change S.σ ⟨p.val.1,p.property.1⟩ (S.proj v) ⊗ₜ[ℂ] T.σ ⟨p.val.2,p.property.2⟩ (T.proj w) =
        S.proj (ρ p.val.1 v) ⊗ₜ[ℂ] T.proj (ρ' p.val.2 w)
      rw [action_proj, action_proj]
    | add _ _ ha hb => simp only [map_add, ha, hb]
  sections := (S.sectionsPair T).trans (BinaryTensor.equiv S.P T.P S.σ T.σ)

theorem prod_proj (v : V) (w : W) :
    (S.prod T).proj (v ⊗ₜ[ℂ] w) = S.proj v ⊗ₜ[ℂ] T.proj w := rfl

theorem prod_eval (x : X) (y : Y) (g : G × H) :
    (S.prod T).eval (x ⊗ₜ[ℂ] y) g = S.eval x g.1 ⊗ₜ[ℂ] T.eval y g.2 :=
  equiv_tmul_eval S.P T.P S.σ T.σ (S.sections x) (T.sections y) g

end Langlands.Aubert.SectionModel
