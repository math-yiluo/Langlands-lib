import Langlands.Endoscopy.Real.ExtensionTransportStatement
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Equivariant transport of extensions to a fixed Hilbert space -/

open scoped SemidirectProduct
open Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t

/-- Pull each action back along an equivalence of restrictions. Schur's lemma
makes the resulting family compatible with all bounded intertwiners. -/
theorem extensionTransport : ExtensionTransportStatement.{u,v,w,s,t} := by
  intro G _ _ A _ _ φ C _ q η π hir hu R hr hm
  choose e he using hr
  let P (ρ : ComponentExtension q η) : Representation ℂ (G ⋊[φ] A) π.Space :=
    (e ρ).symm.toLinearEquiv.conjRingEquiv.toMonoidHom.comp (linearAction (R ρ))
  have hP (ρ) (p : G ⋊[φ] A) (x : π.Space) :
      e ρ (P ρ p x) = (R ρ).action p (e ρ x) :=
    (e ρ).apply_symm_apply _
  let M (ρ : ComponentExtension q η) : SemidirectExtension φ (linearAction π) :=
    ⟨P ρ, by
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro x
      apply (e ρ).injective
      exact (hP ρ (SemidirectProduct.inl g) x).trans (he ρ g x).symm⟩
  have compat (ρ) (j : π.Space →L[ℂ] (R ρ).Space)
      (hj : ∀ g x, j (π.action g x) = (R ρ).action (SemidirectProduct.inl g) (j x))
      (p : G ⋊[φ] A) (x : π.Space) : j ((M ρ).val p x) = (R ρ).action p (j x) := by
    obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hu hir
      ((e ρ).symm.toContinuousLinearMap.comp j) (by
        intro g
        apply ContinuousLinearMap.ext
        intro y
        change (e ρ).symm (j (π.action g y)) = π.action g ((e ρ).symm (j y))
        apply (e ρ).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, hj, he,
          ContinuousLinearEquiv.apply_symm_apply])
    have hjc (y : π.Space) : j y = c • e ρ y := by
      have h : (e ρ).symm (j y) = c • y := DFunLike.congr_fun hc y
      rw [← map_smul, ← h, ContinuousLinearEquiv.apply_symm_apply]
    change j (P ρ p x) = _
    rw [hjc, hP, hjc, map_smul]
  refine ⟨M, ⟨?_, compat⟩, ?_⟩
  · intro ρ χ
    obtain ⟨f, hf⟩ := hm ρ χ
    let j := (e ρ).trans f
    have hj (g : G) (x : π.Space) :
        j (π.action g x) = (R (ρ.twist χ)).action (SemidirectProduct.inl g) (j x) := by
      change f (e ρ (π.action g x)) =
        (R (ρ.twist χ)).action (SemidirectProduct.inl g) (f (e ρ x))
      rw [he, hf]
      change _ = (χ 1 : ℂ) • _
      rw [map_one, Units.val_one, one_smul]
    apply Subtype.ext
    apply MonoidHom.ext
    intro p
    apply LinearMap.ext
    intro x
    change (M (ρ.twist χ)).val p x = (χ p.right : ℂ) • P ρ p x
    apply j.injective
    exact (compat (ρ.twist χ) j.toContinuousLinearMap hj p x).trans (by
      change (R (ρ.twist χ)).action p (f (e ρ x)) = f (e ρ ((χ p.right : ℂ) • P ρ p x))
      rw [hf, map_smul, map_smul, hP])
  · rintro N ⟨_, hN⟩
    funext ρ
    apply Subtype.ext
    apply MonoidHom.ext
    intro p
    apply LinearMap.ext
    intro x
    apply (e ρ).injective
    exact (hN ρ (e ρ).toContinuousLinearMap (he ρ) p x).trans (hP ρ p x).symm

end Langlands.Endoscopy.Real
