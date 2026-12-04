import Langlands.Correspondence.Laumon.PolynomialLineCoordinates
import Langlands.Correspondence.Laumon.ThickOriginLength
import WeilConjectures.AlgebraicGeometry.PolynomialAffineSpace
import WeilConjectures.TraceFormula.Basic

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

/-- The spectrum of a commutative `k`-algebra as a scheme over `k`. -/
abbrev affineSchemeOver (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

private instance {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] :
    LocallyOfFiniteType (affineSchemeOver k R).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

private instance {R : Type u} [CommRing R] [Algebra k R] : QuasiCompact (affineSchemeOver k R).hom :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))

private instance {R : Type u} [CommRing R] [Algebra k R] : IsSeparated (affineSchemeOver k R).hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))

private def specOverMap {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : affineSchemeOver k S ⟶ affineSchemeOver k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) <| by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k S))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap

local notation "A" => affineSchemeOver k k[X]
local notation "Z" F => affineSchemeOver k (AdjoinRoot F)

private abbrev LineIndex : Type u := ULift.{u} (Fin 1)

/-- The polynomial spectrum and the affine-space line agree as schemes over the field. -/
def polynomialLineOverIso (k : Type u) [Field k] :
    affineSchemeOver k k[X] ≅
      Over.mk ((𝔸(LineIndex; Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 (Spec (.of k))) :=
  Over.isoMk (polynomialSpecIsoAffineLine k) (by
    change (polynomialSpecIsoAffineLine k).hom ≫
      ((𝔸(LineIndex; Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _) =
        Spec.map (CommRingCat.ofHom (C : k →+* k[X]))
    rw [Category.comp_id]
    exact polynomialSpecIsoAffineLine_over k)

/-- The rational point of the affine line given by evaluating its coordinate. -/
def polynomialPoint (a : k) : RationalPoint A :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) <| by
    have h : (Polynomial.evalRingHom a).comp (algebraMap k k[X]) = RingHom.id k := by
      ext c
      simp
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k[X])) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id]

theorem polynomialLineOverIso_origin (k : Type u) [Field k] :
    (polynomialPoint (0 : k) ≫ (polynomialLineOverIso k).hom).left =
      AffineSpace.zeroSection LineIndex (Spec (.of k)) :=
  polynomialSpecIsoAffineLine_origin k

private instance : SmoothOfRelativeDimension 1 (affineSchemeOver k k[X]).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (isStandardSmoothOfRelativeDimension_polynomial k))

/-- The inclusion of the vanishing scheme into the affine line, over `k`. -/
def polynomialZeroInclusionOver {R : Type u} [CommRing R] [Algebra k R] (F : R[X]) :
    (Z F) ⟶ affineSchemeOver k R[X] :=
  specOverMap ((AdjoinRoot.mkₐ F).restrictScalars k)

/-- The map to the affine line over `k` with coordinate `F`. -/
def polynomialMapOver {R : Type u} [CommRing R] [Algebra k R] (F : R[X]) :
    affineSchemeOver k R[X] ⟶ A :=
  specOverMap (Polynomial.aeval F)

/-- The vanishing scheme pulls back the origin along the polynomial map, over `k`. -/
theorem isPullback_polynomialZeroInclusionOver {R : Type u} [CommRing R] [Algebra k R]
    (F : R[X]) :
    IsPullback (polynomialZeroInclusionOver (k := k) F) (toPoint (Z F))
      (polynomialMapOver F) (polynomialPoint 0) := by
  apply IsPullback.of_map_of_faithful (Over.forget _)
  change IsPullback (polynomialZeroInclusion F) (toPoint (Z F)).left
    (polynomialMorphism (algebraMap k R) F)
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))
  rw [toPoint_left]
  exact isPullback_polynomialZero (algebraMap k R) F

/-- The zero scheme of a monic polynomial is proper over the ground field. -/
lemma isProper_polynomialZeroOver_of_monic {f : k[X]} (hf : f.Monic) : IsProper (Z f).hom := by
  have : IsFinite (Z f).hom := isFinite_polynomialZeroProjection hf
  infer_instance

/-- The rational point of the positive thickening of the origin on the affine line. -/
def polynomialOriginReduction {m : ℕ} (hm : 0 < m) : RationalPoint (Z ((X : k[X]) ^ m)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (thickOriginResidue (k := k) hm).toRingHom)) <| by
    change Spec.map (CommRingCat.ofHom (thickOriginResidue (k := k) hm).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AdjoinRoot ((X : k[X]) ^ m)))) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
    exact (thickOriginResidue hm).comp_algebraMap

/-- The reduction of the thick origin includes into the affine line at zero. -/
theorem polynomialOriginReduction_comp_inclusion {m : ℕ} (hm : 0 < m) :
    polynomialOriginReduction (k := k) hm ≫ polynomialZeroInclusionOver ((X : k[X]) ^ m) =
      polynomialPoint (0 : k) := by
  ext1
  change Spec.map (CommRingCat.ofHom (thickOriginResidue (k := k) hm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (AdjoinRoot.mk ((X : k[X]) ^ m))) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1

theorem polynomialOriginReduction_covers {m : ℕ} (hm : 0 < m) :
    Set.range (polynomialOriginReduction (k := k) hm).left.base = Set.univ := by
  have : Subsingleton (Z ((X : k[X]) ^ m)).left := subsingleton_thickOrigin hm
  exact Set.range_eq_univ.mpr fun x ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ x⟩

/-- The origin point pulls back to a rational point on a nonempty one-point
étale branch over the thick origin. -/
theorem exists_isPullback_polynomialOriginReduction_of_etale [IsAlgClosed k]
    {m : ℕ} (hm : 0 < m) {B : Over (Spec (.of k))} [Subsingleton B.left]
    (v : B ⟶ Z ((X : k[X]) ^ m)) [Etale v.left] (b : B.left) :
    ∃ r : RationalPoint B, IsPullback (𝟙 (point k)) r (polynomialOriginReduction hm) v := by
  have : IsIso v.left := isIso_etale_thickOrigin hm v.left b
  have : IsIso ((Over.forget (Spec (.of k))).map v) := ‹IsIso v.left›
  have : IsIso v := isIso_of_reflects_iso v (Over.forget (Spec (.of k)))
  exact ⟨polynomialOriginReduction hm ≫ inv v, IsPullback.of_horiz_isIso ⟨by simp⟩⟩

section Family

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "T" => affineSchemeOver k R
local notation "E" => affineSchemeOver k R[X]

/-- A rational point of an affine scheme from an algebra map to the ground field. -/
def affineAlgebraPoint (a : R →ₐ[k] k) : RationalPoint T :=
  Over.homMk (Spec.map (CommRingCat.ofHom a.toRingHom)) <| by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R)) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
    exact a.comp_algebraMap

/-- Project the affine line over the parameter algebra onto the parameter scheme. -/
def polynomialParameterProjection : E ⟶ T :=
  specOverMap Polynomial.CAlgHom

/-- Project the affine line over the parameter algebra onto the ground-field line. -/
def polynomialLineProjection : E ⟶ A :=
  specOverMap (Polynomial.mapAlgHom (Algebra.ofId k R))

/-- Include the affine line at a rational value of the parameter. -/
def polynomialLineFibre (a : R →ₐ[k] k) : A ⟶ E :=
  specOverMap (Polynomial.mapAlgHom a)

/-- The structural map of a polynomial zero scheme to its parameter scheme. -/
def polynomialFamilyProjection (F : R[X]) : (Z F) ⟶ T :=
  polynomialZeroInclusionOver F ≫ polynomialParameterProjection

theorem polynomialFamilyProjection_left (F : R[X]) :
    (polynomialFamilyProjection (k := k) F).left = polynomialZeroProjection F :=
  polynomialZeroInclusion_comp_projection F

/-- Inclusion of the zero scheme at a rational parameter into the family. -/
def polynomialFamilyFibreInclusion (a : R →ₐ[k] k) (F : R[X]) :
    (Z (F.map a.toRingHom)) ⟶ Z F :=
  specOverMap (AdjoinRoot.mapAlgHom a F (F.map a.toRingHom) dvd_rfl)

/-- The polynomial line over the parameter scheme is a product over the ground field. -/
theorem isPullback_polynomialParameterProjection :
    IsPullback (polynomialLineProjection (k := k) (R := R)) polynomialParameterProjection (toPoint A) (toPoint T) := by
  apply IsPullback.of_map_of_faithful (Over.forget _)
  change IsPullback (polynomialLineMap (algebraMap k R))
    (polynomialProjection R) (toPoint A).left (toPoint T).left
  simp only [toPoint_left]
  exact isPullback_polynomialLineMap (algebraMap k R)

/-- The fibre at a rational parameter is the affine line over the ground field. -/
theorem isPullback_polynomialLineFibre (a : R →ₐ[k] k) :
    IsPullback (polynomialLineFibre a) (toPoint A) polynomialParameterProjection (affineAlgebraPoint a) := by
  apply IsPullback.of_map_of_faithful (Over.forget _)
  change IsPullback (polynomialLineMap a.toRingHom) (toPoint A).left
    (polynomialProjection R) (Spec.map (CommRingCat.ofHom a.toRingHom))
  rw [toPoint_left]
  exact isPullback_polynomialLineMap a.toRingHom

/-- Projection to the ground-field line identifies each rational fibre with that line. -/
theorem polynomialLineFibre_comp_projection (a : R →ₐ[k] k) :
    polynomialLineFibre a ≫ polynomialLineProjection = 𝟙 A := by
  ext1
  change polynomialLineMap a.toRingHom ≫ polynomialLineMap (algebraMap k R) = 𝟙 _
  rw [polynomialLineMap, polynomialLineMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Spec.map_id, ← CommRingCat.ofHom_id]
  congr 2
  have h : a.toRingHom.comp (algebraMap k R) = RingHom.id k := a.comp_algebraMap
  rw [Polynomial.mapRingHom_comp, h, Polynomial.mapRingHom_id]

/-- The polynomial zero scheme commutes with specialization of its coefficients. -/
theorem isPullback_polynomialZeroFibre (a : R →ₐ[k] k) (F : R[X]) :
    IsPullback (polynomialFamilyFibreInclusion a F) (polynomialZeroInclusionOver (F.map a.toRingHom))
      (polynomialZeroInclusionOver F) (polynomialLineFibre a) :=
  IsPullback.of_map_of_faithful (Over.forget _)
    (isPullback_polynomialZeroInclusion a.toRingHom F)

/-- The fibre of the polynomial family at a rational parameter value. -/
theorem polynomialFamilyFibreSquare (a : R →ₐ[k] k) (F : R[X]) :
    IsPullback (polynomialFamilyFibreInclusion a F) (toPoint (Z (F.map a.toRingHom)))
      (polynomialFamilyProjection F) (affineAlgebraPoint a) := by
  have h := (isPullback_polynomialZeroFibre a F).paste_vert (isPullback_polynomialLineFibre a)
  rw [comp_toPoint] at h
  exact h

/-- Specializing a polynomial map along a rational fibre specializes its coefficients. -/
theorem polynomialLineFibre_comp_polynomialMapOver (a : R →ₐ[k] k) (F : R[X]) :
    polynomialLineFibre a ≫ polynomialMapOver F = polynomialMapOver (F.map a.toRingHom) := by
  ext1
  change polynomialLineMap a.toRingHom ≫ polynomialMorphism (algebraMap k R) F =
    polynomialMorphism (RingHom.id k) (F.map a.toRingHom)
  unfold polynomialLineMap polynomialMorphism
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp
  · simp

end Family

section SplitFibre

variable {m : ℕ}

local notation "split" a => ∏ i, (X - C (a i))

/-- The point component of the split zero scheme, as a morphism over `k`. -/
def splitRootComponentOver (a : Fin m → k) (ha : Function.Injective a) (i : Fin m) :
    point k ⟶ Z (split a) :=
  Over.homMk (splitRootComponent a ha i) <| by
    change splitRootComponent a ha i ≫ polynomialZeroProjection (split a) = 𝟙 _
    rw [← polynomialZeroInclusion_comp_projection (split a), ← Category.assoc,
      splitRootComponent_comp_inclusion]
    exact Over.w (polynomialPoint (a i))

instance (a : Fin m → k) (ha : Function.Injective a) (i : Fin m) :
    IsOpenImmersion (splitRootComponentOver a ha i).left := by
  change IsOpenImmersion (splitRootComponent a ha i)
  unfold splitRootComponent
  infer_instance

instance (a : Fin m → k) (ha : Function.Injective a) (i : Fin m) :
    IsClosedImmersion (splitRootComponentOver a ha i).left := by
  change IsClosedImmersion (splitRootComponent a ha i)
  unfold splitRootComponent
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin m ↦ k) i))) :=
    IsClosedImmersion.spec_of_surjective _ (Function.surjective_eval i)
  infer_instance

end SplitFibre

end Langlands.Henniart.Laumon
