import Langlands.Geometry.EtaleFrobeniusGeometricPoint
import Langlands.Geometry.EtaleModelPointSections
import Langlands.Geometry.EtaleStrictLocalSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointSpecialization

/-! # The Frobenius action after specializing fixed-point sections -/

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

private theorem residueClosure_char : (ringChar k : κ) = 0 := by
  rw [← map_natCast (localGeometricResidueMap v), ringChar.Nat.cast_ringChar, map_zero]

private theorem residueSpectrum_char : (ringChar k : Γ(Spec[κ], ⊤)) = 0 :=
  Scheme.isOfCharacteristic_Spec (residueClosure_char v)

private theorem residueIterate_comp_geometricFrobenius (j : ℕ) :
    (Spec[κ]).iterateFrobenius (FiniteField.ringChar_prime k) (residueSpectrum_char v)
      (FiniteField.frobeniusExponent k * j) ≫ gκ[j] = 𝟙 _ := by
  have hψ : iterateFrobeniusOfPrime (CommRingCat.of κ) (FiniteField.ringChar_prime k)
      (residueClosure_char v) (FiniteField.frobeniusExponent k * j) =
        (localResidueAction v (gF[j]⁻¹)).toRingHom := by
    apply RingHom.ext
    intro x
    rw [iterateFrobeniusOfPrime_apply]
    change x ^ (ringChar k ^ (FiniteField.frobeniusExponent k * j)) =
      localResidueAction v (gF[j]⁻¹) x
    rw [localResidueAction_geometricFrobeniusLift_pow_inv_apply, pow_mul,
      ← FiniteField.card_eq_ringChar_pow_frobeniusExponent, placeResidueField_card]
  rw [Scheme.iterateFrobenius_Spec (FiniteField.ringChar_prime k) _ (residueClosure_char v), hψ]
  unfold localResidueSpectrumMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (localResidueAction v (gF[j]⁻¹)).toRingHom.comp
      (localResidueAction v gF[j]).toRingHom = RingHom.id κ := by
    apply RingHom.ext
    intro x
    change localResidueAction v (gF[j]⁻¹) (localResidueAction v gF[j] x) = x
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  rw [h]
  exact Spec.map_id _

private theorem genericBaseTriangle :
    tη ≫ tA = tF ≫ sp[algebraMap O F] := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    localClosureIntegers_genericMap]
  exact congrArg (fun h => sp[h])
    (RingHom.ext fun x => closureRingHom_algebraMap v (algebraMap O F x))

private theorem genericBase_fixed (g : LocalGroup v) : sp[g.toRingHom] ≫ tF = tF := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => sp[h]) (RingHom.ext fun x => g.commutes (FinitePlace.embedding v x))

private theorem pointSectionsPullback_coefficients {X Z : Scheme.{u}}
    {S D : ℕᵒᵖ ⥤ ModuleSheaf X R} (α : S ⟶ D)
    (x : Z ⟶ X) (g : Z ⟶ Z) (hg : g ≫ x = x) :
    pointSectionsPullback S x g hg ≫ whiskerRight (whiskerRight α I[x]) (sections Z R) =
      whiskerRight (whiskerRight α I[x]) (sections Z R) ≫ pointSectionsPullback D x g hg := by
  refine NatTrans.ext (funext fun m => ?_)
  let sec := sections Z R
  let β := (projectionInverseImageIso R x x g hg).hom
  let η := (I[x]).map (α.app m)
  let p := sectionsPullback g R
  change ((p.app ((I[x]).obj (S.obj m)) ≫ 𝟙 _) ≫ sec.map (β.app (S.obj m))) ≫ sec.map η =
    sec.map η ≫ ((p.app ((I[x]).obj (D.obj m)) ≫ 𝟙 _) ≫ sec.map (β.app (D.obj m)))
  simp only [Category.comp_id, Category.assoc]
  rw [← sec.map_comp, ← β.naturality, sec.map_comp, ← Category.assoc]
  simpa only [Category.assoc, Functor.comp_map, η, sec] using
    congrArg (fun h => h ≫ sec.map (β.app (D.obj m))) (p.naturality η).symm

set_option maxHeartbeats 2500000 in
/-- The local operator at a fixed point of the closed fibre intertwines with
pullback by the local geometric Frobenius power at a geometric generic point
of the same model. The generic coefficients are identified by the given
comparison on the generic fibre. -/
def fixedPointGenericSections {X X₀ Xs Y : Scheme.{u}}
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
          e.hom ≫ pointSectionsPullback D x.1 gη[j] x.2.2} := by
  let : IsStrictlyHenselianLocalRing A := localClosureIntegers_isStrictlyHenselian v
  let : IsSepClosed κ := (localClosureIntegers_isStrictlyHenselian v).isSepClosed_residueField
  let a := equivariantFixedPointLift v f f₀ c hc pr s hpr hj hFj y
  have hcl : gκ[j] ≫ ((y.1 ≫ pr) ≫ c) = (y.1 ≫ pr) ≫ c := by
    rw [← a.2.2.1, ← Category.assoc, ← localIntegerSpectrumMap_closedGeometricPoint,
      Category.assoc, a.2.2.2]
  have hpoint : gκ[j] ≫ (y.1 ≫ pr) = y.1 ≫ pr :=
    (cancel_mono c).mp (by rw [Category.assoc, hcl])
  have hgen : gη[j] ≫ (tη ≫ a.1) = tη ≫ a.1 := by
    rw [← Category.assoc, ← localIntegerSpectrumMap_genericPoint, Category.assoc, a.2.2.2]
  have ht : (tη ≫ a.1) ≫ f = tF ≫ sp[algebraMap O F] := by
    rw [Category.assoc, a.2.1, genericBaseTriangle v]
  let x := hη.lift (tη ≫ a.1) tF ht
  have hxb : x ≫ b = tη ≫ a.1 := hη.lift_fst _ _ _
  have hxt : x ≫ fη = tF := hη.lift_snd _ _ _
  have hgx : gη[j] ≫ x = x := by
    apply hη.hom_ext
    · rw [Category.assoc, hxb, hgen]
    · rw [Category.assoc, hxt, genericBase_fixed v]
  let e₀ := geometricPointSectionsIso (S ⋙ I[c]) pr y.1
  let e₁ := modelPointSectionsIso S c (y.1 ≫ pr) rfl
  let e₂ := strictLocalSpecializationIso S hS a.2.2.1 (rfl : tη ≫ a.1 = tη ≫ a.1)
  let e₃ := modelPointSectionsIso S b x hxb
  let e₄ := isoWhiskerRight (isoWhiskerRight eD (I[x])) (sections Spec[Ω] R)
  refine ⟨⟨x, hxt, hgx⟩, e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃.symm ≪≫ e₄, ?_⟩
  have he₀ := localOperator_frobeniusCoefficient_eq_pointSectionsPullback f₀ pr Fj j hFj
    (S ⋙ I[c]) y.1 y.2.2 (residueSpectrum_char v) gκ[j] hpoint
    (residueIterate_comp_geometricFrobenius v j)
  have he₁ := modelPointSectionsIso_equivariant S c (y.1 ≫ pr) rfl gκ[j] hpoint hcl
  have he₂ := strictLocalSpecializationIso_equivariant S hS a.2.2.1
    (rfl : tη ≫ a.1 = tη ≫ a.1) a.2.2.2 hcl hgen
    (localIntegerSpectrumMap_closedGeometricPoint v gF[j])
    (localIntegerSpectrumMap_genericPoint v gF[j])
  have he₃ := modelPointSectionsIso_equivariant S b x hxb gη[j] hgx hgen
  have he₃' : pointSectionsPullback S (tη ≫ a.1) gη[j] hgen ≫ e₃.inv =
      e₃.inv ≫ pointSectionsPullback (S ⋙ I[b]) x gη[j] hgx := by
    apply e₃.comp_inv_eq.mpr
    exact (e₃.eq_inv_comp.mpr he₃.symm).trans (Category.assoc _ _ _).symm
  have he₄ := pointSectionsPullback_coefficients eD.hom x gη[j] hgx
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, e₄, isoWhiskerRight_hom]
  rw [reassoc_of% he₀, reassoc_of% he₁, reassoc_of% he₂, reassoc_of% he₃', he₄]

end Langlands.Shimura.PEL.HarrisKottwitz
