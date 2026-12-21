import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Sections

/-! # Injectivity of transport to a larger normalization -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open NormalizationModuli Defect

variable {Y Z W : Scheme.{u}} {ξ : Z ⟶ Y} {η : W ⟶ Y} {I J : Y.IdealSheafData}

private lemma injective_of_bound {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {H : Ideal A} {d : A} (h : IsBounded f d H) (g : B →+* C)
    (hg : Function.Injective (g.comp f)) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨a, ha⟩ := h.bound c
  have hz : a = 0 := by
    apply hg
    rw [map_zero, RingHom.comp_apply, ha, map_mul, hc, mul_zero]
  apply h.regular
  dsimp only
  rw [← ha, hz, map_zero, mul_zero]

private lemma chart_injective [IsFinite ξ] [IsFinite η] [IsSchemeTheoreticallyDominant η]
    (p : W ⟶ Z) (hp : p ≫ ξ = η ≫ 𝟙 Y) (U : Y.affineOpens) {d : Γ(Y, U.1)}
    (hb : IsBounded (ξ.app U.1).hom d (I.ideal U)) (s : Γ(normalizationQuotient ξ, U.1))
    (hs : (normalizationQuotientTransport η ξ (𝟙 Y) p hp).app U.1 s = 0) : s = 0 := by
  have eq : p ≫ ξ = η := hp.trans (Category.comp_id η)
  subst η
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward (p ≫ ξ)
    (SheafOfModules.unit W.ringCatSheaf)
  have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
  obtain ⟨c, rfl⟩ := Modules.QuasicoherentLocal.surjective_app_of_epi (normalizationQuotientπ ξ) U.1 U.2 s
  have eqπ := congrArg (fun t => (t.app U.1).hom c) (transport_π hp)
  have hz : (normalizationQuotientπ (p ≫ ξ)).app U.1 ((p.app (ξ ⁻¹ᵁ U.1)) c) = 0 := by
    refine Eq.trans ?_ (eqπ.symm.trans hs)
    have e : p.appLE (ξ ⁻¹ᵁ U.1) (p ⁻¹ᵁ (ξ ⁻¹ᵁ U.1)) le_rfl = p.app (ξ ⁻¹ᵁ U.1) :=
      Scheme.Hom.appLE_eq_app p
    exact congrArg (fun f => (normalizationQuotientπ (p ≫ ξ)).app U.1 (f.hom c)) e.symm
  obtain ⟨a, ha⟩ := (Stacks.Algebraization.affine_sections_cokernel_exact
    (structureToPushforward (p ≫ ξ)) U ((p.app (ξ ⁻¹ᵁ U.1)) c)).mp hz
  refine (Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ) U c).mpr
    ⟨a, ?_⟩
  exact injective_of_bound hb (p.app (ξ ⁻¹ᵁ U.1)).hom ((p ≫ ξ).app_injective U.1) ha

lemma injective_pull [IsFinite ξ] [IsFinite η] [IsSchemeTheoreticallyDominant η]
    (h : IsBoundedMap ξ J I) {p : W ⟶ Z} (hp : p ≫ ξ = η ≫ 𝟙 Y) :
    Function.Injective (pull hp) := by
  let t := normalizationQuotientTransport η ξ (𝟙 Y) p hp
  change Function.Injective (t.app ⊤).hom
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply local_zero (normalizationQuotient ξ)
  intro x
  obtain ⟨U, hx, d, _, hb⟩ := h.chart x
  refine ⟨U.1, hx, chart_injective p hp U hb _ ?_⟩
  have e := ConcreteCategory.congr_hom (t.mapPresheaf.naturality
    (homOfLE (le_top : U.1 ≤ ⊤)).op) s
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at e
  refine e.trans ?_
  change t.app ⊤ s = 0 at hs
  rw [hs, map_zero]

end Langlands.AlgebraicGeometry.DefectSpecialization
