import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
import Langlands.Geometry.EtaleCorrespondenceRefinement
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

/-! # Local Lefschetz weights under correspondence refinement -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleInverseImage EtaleCorrespondenceCoefficientRefinement
open EtaleCorrespondenceRefinement Langlands.Shimura.Coefficients

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {𝒪 : Type u} [CommRing 𝒪]
variable {X C C' : Scheme.{u}} {c₁ c₂ : C ⟶ X}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}

local notation "I[" f "]" => inverseImage f 𝒪

/-- Transport of coefficient maps to a geometric fibre commutes with
pulling back both legs of a correspondence along a refinement. -/
theorem correspondenceCoefficient_refinement {X₀ C₀ C₀' : Scheme.{u}}
    (pr : X ⟶ X₀) (q : C ⟶ C₀) (q' : C' ⟶ C₀')
    (π : C' ⟶ C) (π₀ : C₀' ⟶ C₀) (hπ : π ≫ q = q' ≫ π₀)
    {g₁ g₂ : C₀ ⟶ X₀}
    (h₁ : c₁ ≫ pr = q ≫ g₁) (h₂ : c₂ ≫ pr = q ≫ g₂)
    (h₁' : (π ≫ c₁) ≫ pr = q' ≫ π₀ ≫ g₁) (h₂' : (π ≫ c₂) ≫ pr = q' ≫ π₀ ≫ g₂)
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪}
    (v : L ⋙ I[g₂] ⟶ L ⋙ I[g₁]) :
    correspondenceCoefficient (pr := pr) (prC := q') h₁' h₂' (refinedCoefficient π₀ v) =
      refinedCoefficient π (correspondenceCoefficient (pr := pr) (prC := q) h₁ h₂ v) := by
  apply NatTrans.ext
  funext n
  let a₁ := (inverseImageComp 𝒪 c₁ π).app (I[pr].obj (L.obj n))
  let a₂ := (inverseImageComp 𝒪 c₂ π).app (I[pr].obj (L.obj n))
  let d₁ := (inverseImageComp 𝒪 g₁ π₀).app (L.obj n)
  let d₂ := (inverseImageComp 𝒪 g₂ π₀).app (L.obj n)
  let Q := inverseImageSquare 𝒪 q π₀ π q' hπ
  let b₁ := (inverseImageSquare 𝒪 pr g₁ c₁ q h₁).app (L.obj n)
  let b₂ := (inverseImageSquare 𝒪 pr g₂ c₂ q h₂).app (L.obj n)
  let b₁' := (inverseImageSquare 𝒪 pr (π₀ ≫ g₁) (π ≫ c₁) q' h₁').app (L.obj n)
  let b₂' := (inverseImageSquare 𝒪 pr (π₀ ≫ g₂) (π ≫ c₂) q' h₂').app (L.obj n)
  change b₂'.hom ≫ I[q'].map (d₂.inv ≫ I[π₀].map (v.app n) ≫ d₁.hom) ≫ b₁'.inv =
      a₂.inv ≫ I[π].map (b₂.hom ≫ I[q].map (v.app n) ≫ b₁.inv) ≫ a₁.hom
  have hp₁ : I[π].map b₁.hom ≫ Q.hom.app (I[g₁].obj (L.obj n)) ≫ I[q'].map d₁.hom =
      a₁.hom ≫ b₁'.hom :=
    inverseImageSquare_comp 𝒪 pr g₁ c₁ q h₁ π₀ π q' hπ h₁' (L.obj n)
  have hp₂ : I[π].map b₂.hom ≫ Q.hom.app (I[g₂].obj (L.obj n)) ≫ I[q'].map d₂.hom =
      a₂.hom ≫ b₂'.hom :=
    inverseImageSquare_comp 𝒪 pr g₂ c₂ q h₂ π₀ π q' hπ h₂' (L.obj n)
  apply (Iso.cancel_iso_hom_left a₂ _ _).mp
  apply (Iso.cancel_iso_hom_right _ _ b₁').mp
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← reassoc_of% hp₂, ← hp₁]
  rw [← (I[q']).map_comp_assoc d₂.hom d₂.inv, d₂.hom_inv_id, (I[q']).map_id, Category.id_comp,
    ← (I[π]).map_comp_assoc b₁.inv b₁.hom, b₁.inv_hom_id, (I[π]).map_id, Category.id_comp]
  have hn := Q.hom.naturality (v.app n)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [← reassoc_of% hn]

/-- Integer multiples of the correspondence coefficient map give the same
multiple after transport to the geometric fibre. -/
theorem correspondenceCoefficient_nsmul {X₀ C₀ : Scheme.{u}}
    {pr : X ⟶ X₀} {q : C ⟶ C₀} {g₁ g₂ : C₀ ⟶ X₀}
    (h₁ : c₁ ≫ pr = q ≫ g₁) (h₂ : c₂ ≫ pr = q ≫ g₂)
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪} (v : L ⋙ I[g₂] ⟶ L ⋙ I[g₁]) (b : ℕ) :
    correspondenceCoefficient (pr := pr) (prC := q) h₁ h₂ (b • v) =
      b • correspondenceCoefficient (pr := pr) (prC := q) h₁ h₂ v := by
  apply NatTrans.ext
  funext n
  simp only [correspondenceCoefficient, NatTrans.comp_app, NatTrans.app_nsmul,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_nsmul,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp]

/-- The local Frobenius operator is linear in the correspondence coefficient map. -/
theorem localOperator_nsmul {Ω : Type u} [Field Ω] {F : X ⟶ X}
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (b : ℕ)
    (y : Spec (.of Ω) ⟶ C) (h : y ≫ c₁ = (y ≫ c₂) ≫ F) :
    localOperator φ (b • v) y h = b • localOperator φ v y h := by
  apply NatTrans.ext
  funext n
  simp only [localOperator, NatTrans.comp_app, NatTrans.app_nsmul,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_nsmul, Preadditive.comp_nsmul]

/-- Taking the λ-adic trace commutes with integer multiples of the operator. -/
theorem lambdaTrace_nsmul (K : Type u) [Field K] [Algebra 𝒪 K]
    {D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (T : D ⟶ D) (b : ℕ) :
    lambdaTrace K (b • T) = b • lambdaTrace K T := by
  have hl : limMap (b • T) = b • limMap T := by
    apply limit.hom_ext
    intro i
    simp only [limMap_π, NatTrans.app_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  have hb : (b • (limMap T).hom).baseChange K = b • (limMap T).hom.baseChange K :=
    _root_.map_nsmul (LinearMap.baseChangeHom 𝒪 K _ _) b _
  simp only [lambdaTrace, hl, ModuleCat.hom_nsmul, hb, _root_.map_nsmul]

/-- A coefficient multiple multiplies the finite sum of local weights. -/
theorem fixedPointSum_nsmul (K : Type u) [Field K] [Algebra 𝒪 K]
    {Ω : Type u} [Field Ω] {F : X ⟶ X} (s : X ⟶ Spec (.of Ω))
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (b : ℕ)
    [Finite (fixedPoints s c₁ c₂ F)] :
    fixedPointSum K s φ (b • v) = b • fixedPointSum K s φ v := by
  let := Fintype.ofFinite (fixedPoints s c₁ c₂ F)
  simp only [fixedPointSum, finsum_eq_sum_of_fintype, localOperator_nsmul, lambdaTrace_nsmul,
    Finset.smul_sum]

/-- Refinement of a correspondence preserves the local weight at each lift of
a fixed geometric point. -/
theorem lambdaTrace_localOperator_refinement (K : Type u) [Field K] [Algebra 𝒪 K]
    {Ω : Type u} [Field Ω] {F : X ⟶ X}
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (π : C' ⟶ C)
    (z : Spec (.of Ω) ⟶ C') (h : (z ≫ π) ≫ c₁ = ((z ≫ π) ≫ c₂) ≫ F)
    (h' : z ≫ (π ≫ c₁) = (z ≫ (π ≫ c₂)) ≫ F) :
    lambdaTrace K (localOperator φ (refinedCoefficient π v) z h') =
      lambdaTrace K (localOperator φ v (z ≫ π) h) := by
  apply trace_baseChange_limMap_eq_of_intertwines K
    (isoWhiskerRight (refinementPointIso S c₁ π z) (sections (Spec (.of Ω)) 𝒪))
  simpa only [localOperator, pointFrobeniusPath, Category.assoc, isoWhiskerRight_hom,
    Functor.whiskerRight_comp] using
    congrArg (fun t => Functor.whiskerRight t (sections (Spec (.of Ω)) 𝒪))
      (pointOperator_refinement φ v π z h h')

/-- The Lefschetz sum multiplies by the covering degree when both legs and the
coefficient map are pulled back along a finite geometric torsor. -/
theorem fixedPointSum_torsor_refinement (K : Type u) [Field K] [Algebra 𝒪 K]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {F : X ⟶ X}
    (s : X ⟶ Spec (.of Ω))
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁])
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action C.Etale Γ)
    (hP : IsFiniteGeometricTorsor C P)
    [Finite (fixedPoints s (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F)] :
    fixedPointSum K s φ (refinedCoefficient P.V.hom v) =
      Fintype.card Γ • fixedPointSum K s φ v := by
  have : Finite (AgreementPoints s (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F) :=
    ‹Finite (fixedPoints s (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F)›
  let w (y : AgreementPoints s c₁ c₂ F) := lambdaTrace K (localOperator φ v y.1 y.2.2)
  calc
    _ = ∑ᶠ z, w (projectAgreementPoint s c₁ c₂ F P.V.hom z) := by
      unfold fixedPointSum
      refine finsum_congr ?_
      intro z
      exact lambdaTrace_localOperator_refinement K φ v P.V.hom z.1
        (projectAgreementPoint s c₁ c₂ F P.V.hom z).2.2 z.2.2
    _ = _ := sum_torsorAgreementPoints c₁ c₂ F P hP s w

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
