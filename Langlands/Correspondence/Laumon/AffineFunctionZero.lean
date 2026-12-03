import Langlands.Correspondence.Laumon.PolynomialZeroFamily

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable {k R : Type u} [CommRing k] [CommRing R]

/-- The vanishing subscheme of a function on an affine scheme. -/
abbrev affineFunctionZero (f : R) : Scheme.{u} :=
  Spec (.of (R ⧸ Ideal.span {f}))

/-- The inclusion of the vanishing subscheme of an affine function. -/
def affineFunctionZeroInclusion (f : R) : affineFunctionZero f ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

instance (f : R) : IsClosedImmersion (affineFunctionZeroInclusion f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The map to the affine line with coordinate the given function. -/
def affineFunctionMorphism (α : k →+* R) (f : R) :
    Spec (.of R) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom α f))

private theorem affineFunctionZero_pushout (α : k →+* R) (f : R) :
    IsPushout (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
      (CommRingCat.ofHom (Polynomial.eval₂RingHom α f))
      (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {f})).comp α))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) := by
  let ψ := CommRingCat.ofHom (Polynomial.eval₂RingHom α f)
  let K : Ideal k[X] := Ideal.span {X - C 0}
  have hK : K.map ψ.hom = Ideal.span {f} := by
    dsimp only [K]
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    simp [ψ]
  let e := (Polynomial.quotientSpanXSubCAlgEquiv (0 : k)).toRingEquiv.toCommRingCatIso
  refine (CommRingCat.isPushout_quotient_of_map_eq ψ K hK).of_iso'
    (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono e.hom).mp
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    simp [e, K, Polynomial.quotientSpanXSubCAlgEquiv_mk]
  · simp [ψ]
  · ext a
    change (Ideal.quotientMap _ ψ.hom (hK ▸ Ideal.le_comap_map)) (Ideal.Quotient.mk K (C a)) =
      Ideal.Quotient.mk (Ideal.span {f}) (α a)
    rw [Ideal.quotientMap_mk]
    simp only [ψ, CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  · simp

/-- The vanishing subscheme of a function pulls back the origin of the affine line
along the map defined by that function. -/
theorem isPullback_affineFunctionZero (α : k →+* R) (f : R) :
    IsPullback (affineFunctionZeroInclusion f)
      (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {f})).comp α)))
      (affineFunctionMorphism α f) (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (affineFunctionZero_pushout α f)).flip

/-- If two functions generate the same ideal, their vanishing schemes are canonically
isomorphic over the affine scheme. -/
def affineFunctionZeroIso {f g : R} (h : Ideal.span {f} = Ideal.span {g}) :
    affineFunctionZero f ≅ affineFunctionZero g :=
  Scheme.Spec.mapIso (Ideal.quotEquivOfEq h).toCommRingCatIso.symm.op

theorem affineFunctionZeroIso_hom_comp_inclusion {f g : R}
    (h : Ideal.span {f} = Ideal.span {g}) :
    (affineFunctionZeroIso h).hom ≫ affineFunctionZeroInclusion g =
      affineFunctionZeroInclusion f := by
  change Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))
  rw [← Spec.map_comp]
  congr 1

/-- Along an affine coordinate map, the thickened origin pulls back to the
vanishing scheme of a unit times the corresponding power of that coordinate. -/
theorem exists_isPullback_affineFunctionPower (α : k →+* R) (t w : R)
    (hw : IsUnit w) (m : ℕ) :
    ∃ v, IsPullback v (affineFunctionZeroInclusion (w * t ^ m))
      (polynomialZeroInclusion ((X : k[X]) ^ m)) (affineFunctionMorphism α t) := by
  let φ := CommRingCat.ofHom (Polynomial.eval₂RingHom α t)
  let K : Ideal k[X] := Ideal.span {X ^ m}
  have hK : K.map φ.hom = Ideal.span {w * t ^ m} := by
    dsimp only [K]
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_left_unit hw]
    congr 1
    simp [φ]
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ.hom (hK ▸ Ideal.le_comap_map))), ?_⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_quotient_of_map_eq φ K hK)

end Langlands.Henniart.Laumon
