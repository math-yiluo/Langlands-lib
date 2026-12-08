import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerInverseSymbolStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalRingEquiv
import Langlands.Covering.KazhdanPatterson.RingEquivSteinberg

/-! # Transport of exceptional Whittaker dimensions under inversion of the symbol

The cover isomorphism lies over the identity of the field and acts by inversion on the
roots of unity. The general transport of the Whittaker dimension conclusion applies to
this isomorphism and the two given torus formulas.
-/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne (SteinbergGroup)

universe u

/-- The nonvanishing and dimension-one conclusions for exceptional Whittaker functionals
transfer from the inverse-symbol cover. -/
theorem kpExceptionalWhittakerInverseSymbol : KPExceptionalWhittakerInverseSymbolStatement.{u} := by
  intro F _ _ _ _ r n _ hn H c hc ψ _ hA hσInv hσ hInv
  let e := RingEquiv.refl F
  let μ := MulEquiv.inv (rootsOfUnity n F)
  have hψ : ∀ k, ψ (typeASteinbergKernelMap e.toRingHom k) = μ (ψ⁻¹ k) := by
    intro k
    have hk : typeASteinbergKernelMap e.toRingHom k = k := by
      apply Subtype.ext
      rw [typeASteinbergKernelMap_coe]
      change SteinbergGroup.map _ (RingHom.id F) _ = _
      rw [SteinbergGroup.map_id, MonoidHom.id_apply]
    rw [hk]
    exact (inv_inv (ψ k)).symm
  have hH : ∀ x y, H (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H⁻¹ x y) := by
    intro x y
    simp only [e, RingEquiv.toMonoidHom_refl', Units.map_id, MonoidHom.id_apply, μ,
      MulEquiv.inv_apply, MonoidHom.inv_apply, inv_inv]
  let Φ := steinbergKPCocycleRingEquiv e μ hc hc ψ⁻¹ ψ hψ H⁻¹ H c n hn hn hA hA hH
  exact kpExceptionalWhittakerExistenceAtCover_ringEquiv e continuous_id continuous_id Φ
    (fun x => steinbergKPCocycleRingEquiv_right e μ hc hc ψ⁻¹ ψ hψ H⁻¹ H c n hn hn hA hA hH x)
    μ (fun a => steinbergKPCocycleRingEquiv_inl e μ hc hc ψ⁻¹ ψ hψ H⁻¹ H c n hn hn hA hA hH a)
    hH hInv

end Langlands.KazhdanPatterson
