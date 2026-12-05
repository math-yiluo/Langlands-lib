import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.ChartModelGaloisIntertwining

/-!
# Endomorphisms of the end trait commuting with arithmetic automorphisms

Let `νs`, `νK`, `νΩ`, `τ` be compatible endomorphisms of the strict ring, its fraction field, the
separable generic closure and the strict residue ring, and let `σ, σ'` be arithmetic automorphisms
with `σ' ∘ νΩ = νΩ ∘ σ` as ring maps. Then the restrictions of `σ, σ'` satisfy the same ring
relation with `νK`, `νs` and `τ`. On schemes, `Spec` reverses composition: the induced endomorphism
`t` of the strict chart and the automorphisms `g_σ`, `g_σ'` induced by `σ`, `σ'` satisfy
`g_σ' ≫ t = t ≫ g_σ` (composition in diagram order), and likewise on the special fibre, the generic
fibre over `K^nr` and the geometric generic fibre. The identification `traitEndInputIso` is
compatible with the identifications `L(g_σ)^* B^nr ≅ B^nr` (`traitEndInputIso_galois`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {σ σ' : Gal(endGenericClosure k/endField k)}
  (hσσ' : σ'.toRingHom.comp νΩ = νΩ.comp σ.toRingHom)

section Rings

include hΩ hσσ' in
/-- The restrictions of `σ, σ'` to the maximal unramified subextension satisfy
`σ' ∘ νK = νK ∘ σ`. -/
theorem unramifiedGalois_comp_comm :
    (unramifiedGalois σ').comp νK = νK.comp (unramifiedGalois σ) := by
  refine RingHom.ext fun x => (algebraMap (endUnramifiedField k) (endGenericClosure k)).injective ?_
  have h₁ := RingHom.congr_fun hΩ (unramifiedGalois σ x)
  have h₂ := RingHom.congr_fun hΩ x
  have h₃ := RingHom.congr_fun hσσ' (algebraMap (endUnramifiedField k) (endGenericClosure k) x)
  exact (congrArg σ'.toRingHom h₂.symm).trans (h₃.trans h₁)

include hK hΩ hσσ' in
/-- The restrictions of `σ, σ'` to the strict ring satisfy `σ' ∘ νs = νs ∘ σ`. -/
theorem strictRingGalois_comp_comm :
    (strictRingGalois σ').comp νs = νs.comp (strictRingGalois σ) := by
  refine RingHom.ext fun x => Subtype.ext ?_
  have h₁ := RingHom.congr_fun hK x
  have h₂ := RingHom.congr_fun (unramifiedGalois_comp_comm νK νΩ hΩ hσσ')
    ((endStrictRing k).subtype x)
  have h₃ := RingHom.congr_fun hK (strictRingGalois σ x)
  exact (congrArg (unramifiedGalois σ') h₁.symm).trans (h₂.trans h₃)

include hK hΩ hτ hσσ' in
/-- The residue automorphisms of `σ, σ'` satisfy `σ' ∘ τ = τ ∘ σ`. -/
theorem strictResidueGalois_comp_comm :
    (strictResidueGalois σ').comp τ = τ.comp (strictResidueGalois σ) := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective y :
    ∃ x, strictResidue k x = y)
  have h₁ := RingHom.congr_fun hτ x
  have h₂ := RingHom.congr_fun (strictResidueGalois_comp σ') (νs x)
  have h₃ := RingHom.congr_fun (strictRingGalois_comp_comm νs νK νΩ hK hΩ hσσ') x
  have h₄ := RingHom.congr_fun hτ (strictRingGalois σ x)
  have h₅ := RingHom.congr_fun (strictResidueGalois_comp σ) x
  exact (congrArg (strictResidueGalois σ') h₁).trans
    (h₂.trans ((congrArg (strictResidue k) h₃).trans (h₄.symm.trans (congrArg τ h₅.symm))))

end Rings

section Schemes

/-- `Spec` of a commutative square of ring endomorphisms. -/
theorem spec_map_ofHom_comm {R : Type u} [CommRing R] {a b c d : R →+* R}
    (h : a.comp b = c.comp d) :
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom b) =
      Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom d) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))

include hK hΩ hσσ' in
/-- On the strict chart, `g_σ' ≫ t = t ≫ g_σ` in diagram order, for `t = g × Spec νs`
(`traitEndStrictChart`) and the automorphisms `g_σ`, `g_σ'` (`strictChartGalois`) of `σ`, `σ'`. -/
theorem traitEndStrictChart_galois :
    strictChartGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') ≫
        traitEndStrictChart ν νs hs f g hg =
      traitEndStrictChart ν νs hs f g hg ≫
        strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ) := by
  apply pullback.hom_ext
  · simp only [strictChartGalois, traitEndStrictChart, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  · simp only [strictChartGalois, traitEndStrictChart, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (spec_map_ofHom_comm (strictRingGalois_comp_comm νs νK νΩ hK hΩ hσσ'))

include hK hΩ hτ hσσ' in
/-- On the strict special fibre, `s_σ' ≫ s = s ≫ s_σ` in diagram order, for `s` the induced
endomorphism (`traitEndSpecial`) and `s_σ`, `s_σ'` the automorphisms of `σ`, `σ'`
(`strictChartSpecialGalois`). -/
theorem traitEndSpecial_galois :
    strictChartSpecialGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') ≫
        traitEndSpecial ν νs τ hs hτ f g hg =
      traitEndSpecial ν νs τ hs hτ f g hg ≫
        strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) := by
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, traitEndSpecial, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (traitEndStrictChart_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
  · simp only [strictChartSpecialGalois, traitEndSpecial, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (spec_map_ofHom_comm (strictResidueGalois_comp_comm νs νK νΩ τ hK hΩ hτ hσσ'))

include hK hΩ hσσ' in
/-- On the generic fibre over `K^nr`, the induced endomorphism (`traitEndGeneric`) and the
automorphisms of `σ`, `σ'` (`strictChartGenericGalois`) satisfy the relation
`(σ' map) ≫ (induced map) = (induced map) ≫ (σ map)` in diagram order. -/
theorem traitEndGeneric_galois :
    strictChartGenericGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') ≫
        traitEndGeneric ν νs νK hs hK f g hg =
      traitEndGeneric ν νs νK hs hK f g hg ≫
        strictChartGenericGalois f σ (strictRingGalois_comp_endStrictRingHom σ) := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, traitEndGeneric, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (traitEndStrictChart_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
  · simp only [strictChartGenericGalois, traitEndGeneric, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (spec_map_ofHom_comm (unramifiedGalois_comp_comm νK νΩ hΩ hσσ'))

include hK hΩ hσσ' in
/-- On the geometric generic fibre, `e_σ' ≫ e = e ≫ e_σ` in diagram order, for `e` the induced
endomorphism (`traitEndGeometricGeneric`) and `e_σ`, `e_σ'` the automorphisms of `σ`, `σ'`
(`traitNearbyGenericGalois`). -/
theorem traitEndGeometricGeneric_galois :
    traitNearbyGenericGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') ≫
        traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg =
      traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg ≫
        traitNearbyGenericGalois f σ (strictRingGalois_comp_endStrictRingHom σ) := by
  apply pullback.hom_ext
  · simp only [traitNearbyGenericGalois, traitEndGeometricGeneric, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (traitEndGeneric_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
  · simp only [traitNearbyGenericGalois, traitEndGeometricGeneric, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (spec_map_ofHom_comm hσσ')

end Schemes

section Input

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- **Compatibility of the input identification with the arithmetic automorphisms.** For
`eT : g_σ' ≫ t = t ≫ g_σ` on the strict chart, in diagram order, with `t = traitEndStrictChart`
and `g_σ = strictChartGalois f σ`, the two composites
`L(t ≫ g_σ)^* B^nr ⟶ (Lg^* B)^nr` through `traitEndInputIso` and the identifications
`L(g_σ)^* B^nr ≅ B^nr` agree. -/
theorem traitEndInputIso_galois
    (eT : strictChartGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') ≫
        traitEndStrictChart ν νs hs f g hg =
      traitEndStrictChart ν νs hs f g hg ≫
        strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ)) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : traitEndStrictChart ν νs hs f g hg ≫
          strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ) =
        traitEndStrictChart ν νs hs f g hg ≫
          strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ))).hom.app
          (strictChartPullback Λ (endStrictRingHom k) f B) ≫
        L((traitEndStrictChart ν νs hs f g hg)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := endStrictRingHom k)
            (f := f) σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app B) ≫
        (traitEndInputIso ν νs hs f g hg Λ B).hom =
      (leftDerivedUpperStarCompOfEq Λ eT).hom.app (strictChartPullback Λ (endStrictRingHom k) f B) ≫
        L((strictChartGalois f σ' (strictRingGalois_comp_endStrictRingHom σ'))^*⟦Λ⟧).map
          (traitEndInputIso ν νs hs f g hg Λ B).hom ≫
        (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := endStrictRingHom k)
          (f := f) σ' (strictRingGalois_comp_endStrictRingHom σ'))).inv.app (L((g)^*⟦Λ⟧).obj B) :=
  leftDerivedUpperStarCompOfEq_inputCoherence Λ (strictChartProjection (endStrictRingHom k) f)
    (traitEndStrictChart_projection ν νs hs f g hg)
    (strictChartGalois_projection (ι := endStrictRingHom k) (f := f) σ
      (strictRingGalois_comp_endStrictRingHom σ))
    (strictChartGalois_projection (ι := endStrictRingHom k) (f := f) σ'
      (strictRingGalois_comp_endStrictRingHom σ')) eT B

end Input

end Langlands.Henniart.Laumon
