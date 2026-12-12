import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointSections
import Langlands.Geometry.EtaleFrobeniusGeometricPoint
import Langlands.Geometry.EtaleModelPointSections
import Langlands.Geometry.EtaleStrictLocalSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzInertiaFixedPointLift

/-! # Inertia and Frobenius on specialized fixed-point sections -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor IsLocalRing NumberField
open Langlands.Cohomology
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback
open Langlands.Geometry.EtaleInverseImage Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {R : Type u} [CommRing R]

local notation "O" => v.valuationSubringAtPrime F
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v
local notation "Fv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "Spec[" T "]" => Spec (CommRingCat.of T)
local notation "sp[" φ "]" => Spec.map (CommRingCat.ofHom φ)
local notation "I[" f "]" => inverseImage f R
local notation "tA" => sp[valuationSubringToLocalClosureIntegers v]
local notation "ts" => Scheme.closedGeometricPoint A
local notation "tη" => sp[ValuationSubring.subtype A]
local notation "tF" => sp[RingHom.comp (algebraMap Fv Ω) (FinitePlace.embedding v)]
local notation "gF[" j "]" => geometricFrobeniusLift v ^ j
local notation "gκ[" j "]" => localResidueSpectrumMap v gF[j]
local notation "gη[" j "]" => sp[RingEquiv.toRingHom (AlgEquiv.toRingEquiv gF[j])]

open private residueSpectrum_char residueIterate_comp_geometricFrobenius genericBaseTriangle
  genericBase_fixed pointSectionsPullback_coefficients from Langlands.Shimura.PEL.HarrisKottwitzFixedPointSections

private theorem pointSectionsPullback_id {X Z : Scheme.{u}}
    (S : ℕᵒᵖ ⥤ ModuleSheaf X R) (x : Z ⟶ X) :
    pointSectionsPullback S x (𝟙 Z) (Category.id_comp x) = 𝟙 _ := by
  refine NatTrans.ext (funext fun m => ?_)
  let G := S.obj m
  change (((sectionsPullback (𝟙 Z) R).app ((I[x]).obj G) ≫ 𝟙 _) ≫
    (sections Z R).map
      ((projectionInverseImageIso R x x (𝟙 Z) (Category.id_comp x)).hom.app G)) = 𝟙 _
  rw [Category.comp_id, projectionInverseImageIso_id R x (𝟙 Z) (Category.id_comp x) rfl]
  simpa only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
    sectionsPullback_id R ((I[x]).obj G)

/-- Every local inertia element fixes the generic point and acts trivially on
the coefficient section diagram at that point. -/
def HasUnramifiedPointSections {Y : Scheme.{u}} (D : ℕᵒᵖ ⥤ ModuleSheaf Y R)
    (x : Spec[Ω] ⟶ Y) : Prop :=
  ∀ g ∈ localInertia v, ∃ hg : sp[g.toRingHom] ≫ x = x,
    pointSectionsPullback D x sp[g.toRingHom] hg = 𝟙 _

set_option maxHeartbeats 2500000 in
/-- The local operator at a fixed point of the closed fibre intertwines with
pullback by the local geometric Frobenius power at a geometric generic point
of the same model. Inertia fixes the generic point and acts trivially on its
coefficient sections. -/
def fixedPointGenericSectionsWithInertia {X X₀ Xs Y : Scheme.{u}}
    (f : X ⟶ Spec[O]) [Smooth f] (f₀ : X₀ ⟶ Spec[k]) (c : X₀ ⟶ X) [Mono c]
    (hc : c ≫ f = f₀ ≫ sp[residue O])
    (pr : Xs ⟶ X₀) (s : Xs ⟶ Spec[κ])
    (hpr : pr ≫ f₀ = s ≫ sp[localGeometricResidueMap v])
    (b : Y ⟶ X) (fη : Y ⟶ Spec[F]) (hη : IsPullback b fη f sp[algebraMap O F])
    (S : ℕᵒᵖ ⥤ ModuleSheaf X R) (hS : ∀ m, IsFiniteLocallyConstantEtaleSheaf (S.obj m))
    (D : ℕᵒᵖ ⥤ ModuleSheaf Y R) (eD : S ⋙ I[b] ≅ D)
    {j : ℕ} (hj : j ≠ 0) {Fj : Xs ⟶ Xs}
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (y : fixedPoints s (𝟙 Xs) (𝟙 Xs) Fj) :
    let L := S ⋙ I[c]
    let T := L ⋙ I[pr]
    let ψ : T ⋙ I[Fj] ⟶ T :=
      (Functor.associator L I[pr] I[Fj]).hom ≫ whiskerLeft L
        (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj)
    Σ x : {x : Spec[Ω] ⟶ Y // x ≫ fη = tF ∧ gη[j] ≫ x = x},
      {e : (((T ⋙ I[𝟙 Xs]) ⋙ I[y.1]) ⋙ sections Spec[κ] R) ≅
          ((D ⋙ I[x.1]) ⋙ sections Spec[Ω] R) //
        (localOperator ψ (𝟙 _) y.1 y.2.2 ≫ e.hom =
          e.hom ≫ pointSectionsPullback D x.1 gη[j] x.2.2) ∧
        HasUnramifiedPointSections v D x.1} := by
  let : IsStrictlyHenselianLocalRing A := localClosureIntegers_isStrictlyHenselian v
  let : IsSepClosed κ := (localClosureIntegers_isStrictlyHenselian v).isSepClosed_residueField
  let a := equivariantFixedPointLiftWithInertia v f f₀ c hc pr s hpr hj hFj y
  have hcl : gκ[j] ≫ ((y.1 ≫ pr) ≫ c) = (y.1 ≫ pr) ≫ c := by
    rw [← a.2.2.1, ← Category.assoc, ← localIntegerSpectrumMap_closedGeometricPoint,
      Category.assoc, a.2.2.2.1]
  have hpoint : gκ[j] ≫ (y.1 ≫ pr) = y.1 ≫ pr :=
    (cancel_mono c).mp (by rw [Category.assoc, hcl])
  have hgen (g : LocalGroup v) (hg : localIntegerSpectrumMap v g ≫ a.1 = a.1) :
      sp[g.toRingHom] ≫ (tη ≫ a.1) = tη ≫ a.1 := by
    rw [← Category.assoc, ← localIntegerSpectrumMap_genericPoint, Category.assoc, hg]
  have ht : (tη ≫ a.1) ≫ f = tF ≫ sp[algebraMap O F] := by
    rw [Category.assoc, a.2.1, genericBaseTriangle v]
  let x := hη.lift (tη ≫ a.1) tF ht
  have hxb : x ≫ b = tη ≫ a.1 := hη.lift_fst _ _ _
  have hxt : x ≫ fη = tF := hη.lift_snd _ _ _
  have hgx (g : LocalGroup v) (hg : sp[g.toRingHom] ≫ (tη ≫ a.1) = tη ≫ a.1) :
      sp[g.toRingHom] ≫ x = x := by
    apply hη.hom_ext
    · rw [Category.assoc, hxb, hg]
    · rw [Category.assoc, hxt, genericBase_fixed v]
  have hgenF : gη[j] ≫ (tη ≫ a.1) = tη ≫ a.1 := hgen _ a.2.2.2.1
  have hgxF : gη[j] ≫ x = x := hgx _ hgenF
  let e₀ := geometricPointSectionsIso (S ⋙ I[c]) pr y.1
  let e₁ := modelPointSectionsIso S c (y.1 ≫ pr) rfl
  let e₂ := strictLocalSpecializationIso S hS a.2.2.1 (rfl : tη ≫ a.1 = tη ≫ a.1)
  let e₃ := modelPointSectionsIso S b x hxb
  let e₄ := isoWhiskerRight (isoWhiskerRight eD (I[x])) (sections Spec[Ω] R)
  refine ⟨⟨x, hxt, hgxF⟩, e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃.symm ≪≫ e₄, ?_, ?_⟩
  · have he₀ := localOperator_frobeniusCoefficient_eq_pointSectionsPullback f₀ pr Fj j hFj
      (S ⋙ I[c]) y.1 y.2.2 (residueSpectrum_char v) gκ[j] hpoint
      (residueIterate_comp_geometricFrobenius v j)
    have he₁ := modelPointSectionsIso_equivariant S c (y.1 ≫ pr) rfl gκ[j] hpoint hcl
    have he₂ := strictLocalSpecializationIso_equivariant S hS a.2.2.1
      (rfl : tη ≫ a.1 = tη ≫ a.1) a.2.2.2.1 hcl hgenF
      (localIntegerSpectrumMap_closedGeometricPoint v gF[j])
      (localIntegerSpectrumMap_genericPoint v gF[j])
    have he₃ := modelPointSectionsIso_equivariant S b x hxb gη[j] hgxF hgenF
    have he₃' : pointSectionsPullback S (tη ≫ a.1) gη[j] hgenF ≫ e₃.inv =
        e₃.inv ≫ pointSectionsPullback (S ⋙ I[b]) x gη[j] hgxF := by
      apply e₃.comp_inv_eq.mpr
      exact (e₃.eq_inv_comp.mpr he₃.symm).trans (Category.assoc _ _ _).symm
    have he₄ := pointSectionsPullback_coefficients eD.hom x gη[j] hgxF
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, e₄, isoWhiskerRight_hom]
    rw [reassoc_of% he₀, reassoc_of% he₁, reassoc_of% he₂, reassoc_of% he₃', he₄]
  · intro g hg
    let ση := sp[g.toRingHom]
    have hgA := a.2.2.2.2 g hg
    have hgη : ση ≫ (tη ≫ a.1) = tη ≫ a.1 := hgen g hgA
    have hgx' : ση ≫ x = x := hgx g hgη
    refine ⟨hgx', ?_⟩
    have hcomm : ts ≫ localIntegerSpectrumMap v g = 𝟙 (Spec[κ]) ≫ ts := by
      rw [localIntegerSpectrumMap_closedGeometricPoint,
        localResidueSpectrumMap_eq_id_of_mem_inertia v hg]
    have hspecial := strictLocalSpecializationIso_equivariant S hS a.2.2.1
      (rfl : tη ≫ a.1 = tη ≫ a.1) hgA (Category.id_comp _) hgη hcomm
      (localIntegerSpectrumMap_genericPoint v g)
    have htrivial : pointSectionsPullback S (tη ≫ a.1) ση hgη = 𝟙 _ := by
      apply (cancel_epi e₂.hom).mp
      exact hspecial.symm.trans
        ((congrArg (fun P => P ≫ e₂.hom) (pointSectionsPullback_id S _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm))
    have hmodel := modelPointSectionsIso_equivariant S b x hxb ση hgx' hgη
    have htrivial' : pointSectionsPullback (S ⋙ I[b]) x ση hgx' = 𝟙 _ := by
      apply (cancel_mono e₃.hom).mp
      exact hmodel.trans ((congrArg (fun P => e₃.hom ≫ P) htrivial).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    have hcoeff := pointSectionsPullback_coefficients eD.hom x ση hgx'
    apply (cancel_epi e₄.hom).mp
    change whiskerRight (whiskerRight eD.hom I[x]) (sections Spec[Ω] R) ≫ _ =
      whiskerRight (whiskerRight eD.hom I[x]) (sections Spec[Ω] R) ≫ _
    rw [← hcoeff, htrivial', Category.id_comp, Category.comp_id]

/-- The specialization of fixed-point sections, with its Frobenius comparison. -/
def frobeniusSectionsOfInertiaFixedPoint {X X₀ Xs Y : Scheme.{u}}
    (f : X ⟶ Spec[O]) [Smooth f] (f₀ : X₀ ⟶ Spec[k]) (c : X₀ ⟶ X) [Mono c]
    (hc : c ≫ f = f₀ ≫ sp[residue O])
    (pr : Xs ⟶ X₀) (s : Xs ⟶ Spec[κ])
    (hpr : pr ≫ f₀ = s ≫ sp[localGeometricResidueMap v])
    (b : Y ⟶ X) (fη : Y ⟶ Spec[F]) (hη : IsPullback b fη f sp[algebraMap O F])
    (S : ℕᵒᵖ ⥤ ModuleSheaf X R) (hS : ∀ m, IsFiniteLocallyConstantEtaleSheaf (S.obj m))
    (D : ℕᵒᵖ ⥤ ModuleSheaf Y R) (eD : S ⋙ I[b] ≅ D)
    {j : ℕ} (hj : j ≠ 0) {Fj : Xs ⟶ Xs}
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (y : fixedPoints s (𝟙 Xs) (𝟙 Xs) Fj) :
    let L := S ⋙ I[c]
    let T := L ⋙ I[pr]
    let ψ : T ⋙ I[Fj] ⟶ T :=
      (Functor.associator L I[pr] I[Fj]).hom ≫ whiskerLeft L
        (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj)
    Σ x : {x : Spec[Ω] ⟶ Y // x ≫ fη = tF ∧ gη[j] ≫ x = x},
      {e : (((T ⋙ I[𝟙 Xs]) ⋙ I[y.1]) ⋙ sections Spec[κ] R) ≅
          ((D ⋙ I[x.1]) ⋙ sections Spec[Ω] R) //
        localOperator ψ (𝟙 _) y.1 y.2.2 ≫ e.hom =
          e.hom ≫ pointSectionsPullback D x.1 gη[j] x.2.2} :=
  let a := fixedPointGenericSectionsWithInertia v f f₀ c hc pr s hpr b fη hη S hS D eD hj hFj y
  ⟨a.1, a.2.1, a.2.2.1⟩

end Langlands.Shimura.PEL.HarrisKottwitz
