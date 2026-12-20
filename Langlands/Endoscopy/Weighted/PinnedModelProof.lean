import Langlands.Endoscopy.Weighted.PinnedModel
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.GroupScheme.IntegralModel.GenericCoefficientDescent
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Descent of the integral automorphism from the pinned chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison

universe u v w

section Model

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} {M : IntegralModel R K G} {f g : G ≅ G}

private theorem integral_inner {x : rationalPoints G} (hx : x ∈ M.integralPoints) :
    Nonempty (M.Iso M (G.innerIso x)) := by
  obtain ⟨y, rfl⟩ := (M.mem_integralPoints x).mp hx
  refine ⟨M.group.innerIso y, ?_⟩
  rw [baseChange_innerIso_hom, innerIso_hom_comp]
  rfl

private def compose_model (e : M.Iso M f) (l : M.Iso M g) : M.Iso M (f ≪≫ g) where
  iso := e.iso ≪≫ l.iso
  generic_comm := by
    rw [Iso.trans_hom, Functor.map_comp, Category.assoc, l.generic_comm,
      ← Category.assoc, e.generic_comm, Category.assoc, Iso.trans_hom]

private def cancel_model (e : M.Iso M (f ≪≫ g)) (l : M.Iso M g) : M.Iso M f where
  iso := e.iso ≪≫ l.iso.symm
  generic_comm := by
    apply (cancel_mono g.hom).mp
    rw [Category.assoc, ← l.generic_comm, ← Category.assoc, ← Functor.map_comp,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      e.generic_comm, Category.assoc, Iso.trans_hom]

end Model

section Points

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem map_comp_point (f g : G ⟶ G) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem onto_point (f : G ≅ G) : Function.Surjective (rationalPoints.map f.hom) := by
  intro x
  refine ⟨rationalPoints.map f.inv x, ?_⟩
  rw [← map_comp_point, Iso.inv_hom_id, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

private theorem point_conjugation (f : G ≅ G) (t x : rationalPoints G) :
    rationalPoints.map (f ≪≫ G.innerIso t).hom x = t * rationalPoints.map f.hom x * t⁻¹ := by
  rw [Iso.trans_hom, map_comp_point, rationalPoints_map_innerIso]
  rfl

private theorem chart_action {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {o : X} {β : Aut G} (hβ : ∀ x, rationalPoints.map β.asIso.hom x = B.ad o x)
    (ξ : X) (x : rationalPoints G) :
    rationalPoints.map (chartAutomorphism B o β ξ).asIso.hom x = B.ad ξ x := by
  obtain ⟨y, rfl⟩ := (B.chart o).surjective ξ
  change rationalPoints.map (β.asIso ≪≫ G.innerIso ((B.chart o).symm (B.chart o y))).hom x =
    B.ad (B.left y o) x
  rw [Equiv.symm_apply_apply, point_conjugation, hβ, B.ad_left]
  rfl

end Points

private theorem central_difference {A : Type*} [Group A] (s : MulAut A)
    (f g : A →* A) (t : A) (hf : Function.Surjective f)
    (h : ∀ x, f x = t * g x * t⁻¹) (hsf : ∀ x, s (f x) = f (s x))
    (hsg : ∀ x, s (g x) = g (s x)) : s t * t⁻¹ ∈ Subgroup.center A := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, rfl⟩ := s.surjective y
  have he : f (s z) = s t * g (s z) * (s t)⁻¹ := by
    rw [← hsf, h, map_mul, map_mul, map_inv, hsg]
  calc
    _ = s t * g (s z) * t⁻¹ := by rw [he]; group
    _ = _ := by rw [h]; group

private theorem integer_intersection (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [(valuation F).HasExtension (valuation E)] (x : F) :
    algebraMap F E x ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ x ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  have hr {K : Type u} [Field K] [ValuativeRel K] (a : K) :
      a ∈ Set.range (algebraMap ↥𝒪[K] K) ↔ valuation K a ≤ 1 := by
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · exact fun ha => ⟨⟨a, ha⟩, rfl⟩
  rw [hr, hr]
  exact Valuation.HasExtension.val_map_le_one_iff (valuation F) (valuation E) x

set_option maxHeartbeats 800000 in
/-- The model action obtained by descent and the integral extension subgroup. -/
theorem pinnedModel : PinnedModelStatement.{u, v, w} := by
  intro F E _ _ _ _ _ _ G M _ X B U β τ t h
  let P := GroupScheme.baseChange (Spec.algebraMap F E)
  let N := M.baseChange ↥𝒪[E] E
  let f := rationalPoints.map (P.map τ.asIso.hom)
  let g := rationalPoints.map (P.map β.asIso.hom)
  have he (y) : f y = t * g y * t⁻¹ := by
    change rationalPoints.map (P.mapIso τ.asIso).hom y = _
    rw [show P.mapIso τ.asIso = _ from h.pinned]
    exact point_conjugation _ _ _
  have hz (σ : E ≃ₐ[F] E) : rationalConjugate F E G σ t * t⁻¹ ∈ Subgroup.center _ := by
    apply central_difference (rationalConjugate F E G σ) f g t (onto_point (P.mapIso τ.asIso)) he
    · exact rationalConjugate_naturality F E τ.asIso.hom σ
    · exact rationalConjugate_naturality F E β.asIso.hom σ
  obtain ⟨e⟩ := h.integral
  have eE : N.Iso N (P.mapIso τ.asIso) := e.baseChangeCoefficients ↥𝒪[E] E
  refine ⟨?_, hz, ?_⟩
  · intro ξ
    refine ⟨chart_action h.action ξ, ?_⟩
    intro hξ
    classical
    have hm : ∃ a ∈ U.K, B.left a U.origin = ξ := by
      simpa [TwistedUnit.test, Set.indicator] using hξ
    obtain ⟨a, ha, rfl⟩ := hm
    rw [h.level] at ha
    obtain ⟨ea⟩ := integral_inner ha
    obtain ⟨et⟩ := integral_inner h.correction
    have ep : N.Iso N (P.mapIso β.asIso ≪≫ (baseChanged F E G).innerIso t) := by
      rw [← h.pinned]
      exact eE
    obtain ⟨hs, hf, _⟩ := valuationInteger_fpqc (valuation F) (valuation E)
    let eb : M.Iso M β.asIso :=
      IntegralModel.Iso.descendFromCoefficients ↥𝒪[E] E (cancel_model ep et)
    have ea' : (B.chart U.origin).symm (B.left a U.origin) = a :=
      (B.chart U.origin).symm_apply_apply a
    dsimp only [chartAutomorphism]
    rw [ea']
    exact ⟨(compose_model eb ea).toHom, (compose_model eb ea).iso.isIso_hom⟩
  · intro C _ φ θ hφ
    constructor
    · refine ⟨N.integralPoints, h.correction, ?_, ?_⟩
      · intro y hy
        rw [hφ]
        exact eE.toHom.map_mem_integralPoints hy
      · rw [h.level]
        exact (M.integralPoints_eq_comap_baseChange ↥𝒪[E] E (integer_intersection F E)).symm
    · intro p a b ha hpa hθ hb hpb hc
      refine ⟨⟨ha, hpa, hθ⟩, ⟨hb, hpb⟩, ?_, ?_, fun σ => ⟨hz σ, hc σ⟩⟩
      · intro x
        rw [hφ, ← h.action, rationalExtend_map]
        exact he _
      · intro σ y
        rw [hφ, hφ]
        exact rationalConjugate_naturality F E τ.asIso.hom σ y

end Langlands.Endoscopy.Weighted
