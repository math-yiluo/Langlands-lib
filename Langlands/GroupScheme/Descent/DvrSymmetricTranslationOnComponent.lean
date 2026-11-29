import Langlands.GroupScheme.FieldSymmetricTranslationFibre
import Langlands.AlgebraicGeometry.Picard.VerticalLineBundleClasses
import Langlands.AlgebraicGeometry.SmoothDvrPointedIntegralFibreOpen
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof

/-! # Symmetric translation powers on a pointed integral DVR scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace Langlands.GroupScheme.SymmetricTranslationFamily

open VerticalLineBundle

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

/-- On a pointed integral test scheme over a DVR, a symmetric translation by
a section of an affine, geometrically integral parameter scheme is a torsion
class. The affine parameter scheme must contain a lift of the unit. -/
theorem exists_pow_atSection_eq_one_over_dvr
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (G : GroupScheme (Spec (CommRingCat.of R)))
    (X A : Over (Spec (CommRingCat.of R)))
    [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    [IsAffine A.left] [Smooth A.hom] [GeometricallyIntegral A.hom]
    (z : RationalPoint R X) (v : X ⟶ G.X) (i : A ⟶ G.X)
    (e a : RationalPoint R A) (he : e ≫ i = η[G.X])
    (L : LineBundle G.X.left) :
    ∃ n : ℕ, 0 < n ∧ pull (atSection X A a).left (familyClass G v i (cls L)) ^ n = 1 := by
  let S := Spec (CommRingCat.of R)
  let K := FractionRing R
  let B := Spec (CommRingCat.of K)
  let β : B ⟶ S := Spec.algebraMap R K
  have : IsOpenImmersion β := isOpenImmersion_spec_fractionRing_of_dvr R K
  let P := (space X A).left
  let q : P ⟶ X.left := pullback.fst X.hom A.hom
  let r : P ⟶ A.left := pullback.snd X.hom A.hom
  let p := q ≫ X.hom
  have : Smooth q := inferInstanceAs (Smooth (pullback.fst X.hom A.hom))
  have : Smooth p := inferInstanceAs (Smooth (q ≫ X.hom))
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst X.hom A.hom))
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsIntegral P := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have : IsAffineHom A.hom := inferInstance
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (q ≫ X.hom))
  have : QuasiSeparated p := inferInstanceAs (QuasiSeparated (q ≫ X.hom))
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated p
  let X₀ := pullback X.hom β
  let A₀ := pullback A.hom β
  let jX : X₀ ⟶ X.left := pullback.fst X.hom β
  let jA : A₀ ⟶ A.left := pullback.fst A.hom β
  let pX : X₀ ⟶ B := pullback.snd X.hom β
  let pA : A₀ ⟶ B := pullback.snd A.hom β
  let P₀ := pullback r jA
  let jP : P₀ ⟶ P := pullback.fst r jA
  let r₀ : P₀ ⟶ A₀ := pullback.snd r jA
  have hPA : IsPullback jP r₀ r jA := IsPullback.of_hasPullback r jA
  have hA : IsPullback jA pA A.hom β := IsPullback.of_hasPullback A.hom β
  have hX : IsPullback jX pX X.hom β := IsPullback.of_hasPullback X.hom β
  have hP : IsPullback jP (r₀ ≫ pA) p β := by
    change IsPullback jP (r₀ ≫ pA) (q ≫ X.hom) β
    rw [pullback.condition]
    exact hPA.paste_vert hA
  let q₀ : P₀ ⟶ X₀ := pullback.lift (jP ≫ q) (r₀ ≫ pA)
    (by rw [Category.assoc, hP.w])
  have hq₀ : q₀ ≫ jX = jP ≫ q := pullback.lift_fst ..
  have hq₀' : q₀ ≫ pX = r₀ ≫ pA := pullback.lift_snd ..
  have hprod : IsPullback q₀ r₀ pX pA := by
    apply IsPullback.of_right (h₁₂ := jX) (v₁₃ := X.hom) (h₂₂ := β) _ hq₀' hX
    rw [hq₀, ← hA.w]
    exact hPA.paste_horiz (IsPullback.of_hasPullback X.hom A.hom)
  have hz : z.left ≫ X.hom = 𝟙 S := Over.w z
  let z₀ : B ⟶ X₀ := pullback.lift (β ≫ z.left) (𝟙 _)
    (by rw [Category.assoc, hz, Category.comp_id, Category.id_comp])
  have hz₀ : z₀ ≫ pX = 𝟙 B := pullback.lift_snd ..
  have hz₀' : z₀ ≫ jX = β ≫ z.left := pullback.lift_fst ..
  have : Nonempty X₀ := ⟨z₀ (IsLocalRing.closedPoint K)⟩
  have : IsIntegral X₀ := isIntegral_of_isOpenImmersion jX
  have : Smooth pX := inferInstanceAs (Smooth (pullback.snd X.hom β))
  have : GeometricallyConnected pX := geometricallyConnected_of_smooth_connected_section pX z₀ hz₀
  have : GeometricallyIrreducible pX :=
    LangWeil.geometricallyIrreducible_of_smooth_of_geometricallyConnected pX inferInstance inferInstance
  have : GeometricallyReduced pX := SmoothReducedProof.geometricallyReduced_of_smooth pX
  have : GeometricallyIntegral pX := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible pX
  have : GeometricallyIntegral r₀ := MorphismProperty.of_isPullback hprod inferInstance
  have : Smooth r₀ := MorphismProperty.of_isPullback hprod inferInstance
  have : QuasiCompact r₀ := MorphismProperty.of_isPullback hprod inferInstance
  have : QuasiSeparated r₀ := MorphismProperty.of_isPullback hprod inferInstance
  have : GeometricallyIntegral pA := inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom β))
  have : Subsingleton B := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsIntegral A₀ := GeometricallyIntegral.isIntegral_of_subsingleton pA
  have : IsAffine A₀ := inferInstanceAs (IsAffine (pullback A.hom β))
  have : Smooth pA := inferInstanceAs (Smooth (pullback.snd A.hom β))
  have : IsLocallyNoetherian A₀ := LocallyOfFiniteType.isLocallyNoetherian pA
  have : IsLocallyNoetherian P₀ := LocallyOfFiniteType.isLocallyNoetherian r₀
  have : IsIntegral P₀ := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian r₀
  have : CompactSpace P₀ := QuasiCompact.compactSpace_of_compactSpace r₀
  have : QuasiSeparatedSpace P₀ := quasiSeparatedSpace_of_quasiSeparated r₀
  let t : A.left ⟶ P := pullback.lift (A.hom ≫ z.left) (𝟙 _)
    (by rw [Category.assoc, hz, Category.comp_id, Category.id_comp])
  have htq : t ≫ q = A.hom ≫ z.left := pullback.lift_fst ..
  have htr : t ≫ r = 𝟙 A.left := pullback.lift_snd ..
  let t₀ : A₀ ⟶ P₀ := hprod.lift (pA ≫ z₀) (𝟙 _)
    (by rw [Category.assoc, hz₀, Category.comp_id, Category.id_comp])
  have ht₀ : t₀ ≫ r₀ = 𝟙 A₀ := hprod.lift_snd ..
  have ht₀j : t₀ ≫ jP = jA ≫ t := by
    apply pullback.hom_ext
    · change (t₀ ≫ jP) ≫ q = (jA ≫ t) ≫ q
      rw [Category.assoc, Category.assoc, ← hq₀, hprod.lift_fst_assoc, Category.assoc, hz₀',
        htq, ← hA.w_assoc]
    · change (t₀ ≫ jP) ≫ r = (jA ≫ t) ≫ r
      rw [Category.assoc, hPA.w, ← Category.assoc, ht₀, Category.id_comp,
        Category.assoc, htr, Category.comp_id]
  let D := Γ(A₀, ⊤)
  let F := FractionRing D
  let ζ := Spec.algebraMap D F
  let f₀ := ζ ≫ A₀.isoSpec.inv
  let f := f₀ ≫ jA
  let b := f ≫ A.hom
  let r' := r₀ ≫ A₀.isoSpec.hom
  let Z := Over.mk (pullback.snd r' ζ)
  let j : Z.left ⟶ P₀ := pullback.fst r' ζ
  have hjr : j ≫ r₀ = Z.hom ≫ f₀ := by
    apply (cancel_mono A₀.isoSpec.hom).mp
    change (pullback.fst r' ζ ≫ r₀) ≫ A₀.isoSpec.hom =
      (pullback.snd r' ζ ≫ ζ ≫ A₀.isoSpec.inv) ≫ A₀.isoSpec.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact pullback.condition
  let w : (Over.map b).obj Z ⟶ space X A := Over.homMk (j ≫ jP) (by
    change (j ≫ jP) ≫ (q ≫ X.hom) = Z.hom ≫ f ≫ A.hom
    rw [Category.assoc, pullback.condition, ← Category.assoc jP, hPA.w,
      ← Category.assoc, ← Category.assoc, hjr]
    simp only [f, Category.assoc])
  have hw : w.left ≫ (parameter X A).left = Z.hom ≫ f := by
    change (j ≫ jP) ≫ r = Z.hom ≫ f₀ ≫ jA
    rw [Category.assoc, hPA.w, ← Category.assoc, hjr, Category.assoc]
  have : IsSeparated A.hom := inferInstanceAs (IsSeparated A.hom)
  have : Smooth Z.hom := inferInstanceAs (Smooth (pullback.snd r' ζ))
  have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (pullback.snd r' ζ))
  have : QuasiSeparated Z.hom := inferInstanceAs (QuasiSeparated (pullback.snd r' ζ))
  let c := familyClass G v i (cls L)
  obtain ⟨n, hn, hvan⟩ := exists_pow_pullback_eq_one_of_field G F b i e he v L f rfl Z w hw
  change pull (j ≫ jP) c ^ n = 1 at hvan
  have hvan' : pull j (pull jP (c ^ n)) = 1 := by
    exact (LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso j jP (c ^ n)).trans
      ((map_pow (pull (j ≫ jP)) c n).trans hvan)
  have hfX : ∀ x : A₀, UniqueFactorizationMonoid (A₀.presheaf.stalk x) := fun x ↦
    (asIso (jA.stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (SmoothDvrCodimensionOneOpen.factorial_stalk R A.hom (jA x))
  have hfY : ∀ y : P₀, UniqueFactorizationMonoid (P₀.presheaf.stalk y) := fun y ↦
    (asIso (jP.stalkMap y)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (SmoothDvrCodimensionOneOpen.factorial_stalk R p (jP y))
  have h₀ := eq_pullback_section_of_fractionField r₀ t₀ ht₀ hfX hfY A₀.isoSpec.hom
    (genericPoint_eq_of_isOpenImmersion A₀.isoSpec.hom) (pull jP (c ^ n)) hvan'
  let m := pull t (c ^ n)
  have h₁ : pull jP (c ^ n) = pull jP (pull r m) := by
    refine h₀.trans ?_
    simp only [m, LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso]
    congr 2
    rw [Category.assoc r₀, ht₀j, ← hPA.w_assoc]
  let jη := pullback.fst p β
  let H := hP.isoPullback
  have hjη : H.inv ≫ jP = jη := hP.isoPullback_inv_fst
  have hη : pull jη (c ^ n) = pull jη (pull r m) := by
    have hcomp (d : Pic P) :
        pull H.inv (pull jP d) = pull jη d :=
      LineBundle.pullbackHom_comp_eq pullbackTensorComparisonIsIso H.inv jP hjη d
    exact (hcomp _).symm.trans ((congrArg (pull H.inv) h₁).trans (hcomp _))
  let s := (atSection X A e).left
  let u := (atSection X A a).left
  have hs : s ≫ q = 𝟙 X.left := congrArg Over.Hom.left (atSection_first e)
  have hu : u ≫ q = 𝟙 X.left := congrArg Over.Hom.left (atSection_first a)
  have hsr : s ≫ r = X.hom ≫ e.left := congrArg Over.Hom.left (atSection_parameter e)
  have hur : u ≫ r = X.hom ≫ a.left := congrArg Over.Hom.left (atSection_parameter a)
  have eclass := equal_section_classes_of_fractionField_parameterClass q s u hs hu
    (SmoothDvrCodimensionOneOpen.factorial_stalk R X.hom)
    (SmoothDvrCodimensionOneOpen.factorial_stalk R p) X.hom
    (PrimeDivisor.map_genericPoint_eq X.hom) r a.left e.left hur hsr (c ^ n) m hη
  have hunit : pull s c = 1 := pullback_atUnit G v i (cls L) e he
  refine ⟨n, hn, (map_pow (pull u) c n).symm.trans (eclass.trans ?_)⟩
  exact (map_pow (pull s) c n).trans ((congrArg (· ^ n) hunit).trans (one_pow n))

end Langlands.GroupScheme.SymmetricTranslationFamily
