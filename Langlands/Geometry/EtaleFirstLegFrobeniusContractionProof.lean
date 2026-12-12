import Langlands.Geometry.EtaleFirstLegFrobeniusFixedLocus
import Langlands.Geometry.EtaleSupportOpen
import Langlands.Geometry.RestrictSupportTrace

/-! # Contraction for a positive Frobenius twist with étale first leg -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

/-- A positive model Frobenius twist with étale first leg has finitely many fixed rational
points. At each point a contracting support restriction preserves the local term. -/
theorem etaleFirstLegFrobeniusContracting : EtaleFirstLegFrobeniusContractingStatement.{u} := by
  intro k₀ _ _ k _ _ _ ℓ _ _ _ X _ _ _ X₀ f₀ p Φ hΦ K c _ d m hm h₂
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed k₀
  let F₀ : c.FixedLocus :=
    { F := equalizer c.c₁ c.c₂
      locallyOfFiniteType := by
        rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
        infer_instance
      quasiCompact := by
        rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
        infer_instance
      isSeparated := by
        rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
        infer_instance
      ι := equalizer.ι _ _
      w := equalizer.condition _ _
      isLimit := equalizerIsEqualizer _ _ }
  refine ⟨F₀.finite_fixedRationalPoints_of_etale_frobenius hΦ hm h₂, ?_⟩
  intro y
  obtain ⟨W, z, hz, hc⟩ := Correspondence.exists_isContractingAt_restrictSupport_of_etale_frobenius
    hΦ hm h₂ y
  refine ⟨W, z, hz, hc, ?_⟩
  intro F
  let hF := F.isOpenImmersion_liftPoint_of_etale_frobenius hΦ hm h₂ y
  refine ⟨hF, ?_⟩
  intro G
  let c' := c.restrictSupport W
  let j := c.supportOpenInclusion W
  let _ : Etale c'.c₁.left := inferInstanceAs (Etale (W.ι ≫ c.c₁.left))
  have h₂' : c'.c₂ = (j ≫ d) ≫ frobeniusIterate Φ m := by
    change j ≫ c.c₂ = _
    rw [h₂, Category.assoc]
  let hG := G.isOpenImmersion_liftPoint_of_etale_frobenius hΦ hm h₂'
    ⟨z, hc.comp_c₁_eq_comp_c₂⟩
  refine ⟨hG, ?_⟩
  let _ : IsOpenImmersion (F.liftPoint y.1 y.2).left := hF
  let _ : IsOpenImmersion (G.liftPoint z hc.comp_c₁_eq_comp_c₂).left := hG
  exact Correspondence.localTerm_liftPoint_restrictSupport F G hz hc.comp_c₁_eq_comp_c₂

end AlgebraicGeometry.ProEtale.CondensedRing
