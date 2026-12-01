import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FunctionFieldPoints
import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.EndRingDvr
import Langlands.Correspondence.Laumon.TameCoverFibres
import Langlands.Correspondence.Laumon.BoundaryMonodromy
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# The end field at `0` and the function field of the affine line

Let `k` be a field, `A = affineLine k` the affine line over `k` and `K(A)` its function field.
The end field `endField k` (the separable closure of `k(x)` in `k((x))`, with uniformizer `t`
the image of the coordinate) receives `K(A)` through the local ring of `A` at the origin:

* `lineSectionsEquiv`: the ring of global sections of `A` is `k[X]`; `originEndSections` sends
  a polynomial `p` to `p(t)` in `endField k`, and is injective. Its spectrum is the map
  `puncturedEndToLine k .zero` followed by `A → Spec Γ(A, ⊤)` (`specMap_originEndSections`).
* `originPoint k`: the image in `A` of the closed point of the end trait at `0`;
  `fourierPoint_zero` identifies it with the rational point `0` of `A`.
* `originStalkHom`: the map from the local ring of `A` at `originPoint k` to `endField k`
  through the end ring. It agrees with `originEndSections` on global sections
  (`originStalkHom_germ`) and is injective (`originStalkHom_injective`), because the local ring
  is a localization of `k[X]`.
* `originFunctionFieldHom : K(A) →+* endField k`: the extension of `originStalkHom` to the
  fraction field. The composite `Spec (endField k) → Spec K(A) → 𝔾_m` of its spectrum with the
  generic point of `𝔾_m` is `puncturedEndToGm k .zero`
  (`specMap_originFunctionFieldHom_comp_curveGenericPoint`), and its image contains `k(x)`
  (`exists_originFunctionFieldHom_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

section Sections

variable (k : Type u) [Field k]

/-- The ring of global sections of the affine line is the polynomial ring. -/
def lineSectionsEquiv : Γ(affineLine k, ⊤) ≃+* k[X] :=
  ((Scheme.Γ.mapIso (affineLine.isoSpecPolynomial k).op).symm ≪≫
    Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv

/-- Evaluation of polynomials at the uniformizer `t` of the end field. -/
abbrev originEndEval : k[X] →+* endField k :=
  Polynomial.eval₂RingHom ((endRing k).subtype.comp (endConstantHom k)) (endLineCoordinate k .zero)

/-- Evaluation at `t` is the inclusion `k[X] → k(x) → endField k`. -/
theorem originEndEval_eq :
    originEndEval k = (algebraMap (RatFunc k) (endField k)).comp (algebraMap k[X] (RatFunc k)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [endConstantHom]
  · simp [endLineCoordinate, FourierEnd.coordinateExponent, endUniformizer]

/-- Evaluation at `t` is injective. -/
theorem originEndEval_injective : Function.Injective (originEndEval k) := by
  rw [originEndEval_eq]
  exact (algebraMap (RatFunc k) (endField k)).injective.comp
    (IsFractionRing.injective k[X] (RatFunc k))

/-- The ring map of global sections of the map of the punctured end trait at `0` to the affine
line: a polynomial `p` goes to `p(t)`. -/
def originEndSections : Γ(affineLine k, ⊤) →+* endField k :=
  (originEndEval k).comp (lineSectionsEquiv k).toRingHom

/-- The map of global sections to the end field is injective. -/
theorem originEndSections_injective : Function.Injective (originEndSections k) :=
  (originEndEval_injective k).comp (lineSectionsEquiv k).injective

/-- The spectrum of `originEndSections k` is the punctured end trait at `0` followed by the
map of the affine line to the spectrum of its global sections. -/
theorem specMap_originEndSections :
    Spec.map (CommRingCat.ofHom (originEndSections k)) =
      puncturedEndToLine k .zero ≫ (affineLine k).toSpecΓ := by
  rw [puncturedEndToLine, Category.assoc, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

end Sections

section Stalk

variable (k : Type u) [Field k]

/-- The origin of the affine line, as the image of the closed point of the end trait at `0`. -/
abbrev originPoint : affineLine k := endTraitToChart k .zero (closedPoint (endRing k))

/-- The ring map from the local ring of the affine line at the origin to the end field, through
the end ring. -/
def originStalkHom : (affineLine k).presheaf.stalk (originPoint k) →+* endField k :=
  (endRing k).subtype.comp (Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom

/-- The spectrum of `originStalkHom k`, followed by the map from the spectrum of the local ring,
is the punctured end trait at `0`. -/
theorem specMap_originStalkHom :
    Spec.map (CommRingCat.ofHom (originStalkHom k)) ≫
        (affineLine k).fromSpecStalk (originPoint k) = puncturedEndToLine k .zero := by
  rw [originStalkHom, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  exact puncturedEndToTrait_comp_endTraitToChart_zero k

/-- On germs of global sections, `originStalkHom k` is `originEndSections k`. -/
theorem originStalkHom_germ (a : Γ(affineLine k, ⊤)) :
    originStalkHom k ((affineLine k).presheaf.germ ⊤ (originPoint k) trivial a) =
      originEndSections k a := by
  have h : (affineLine k).presheaf.germ ⊤ (originPoint k) trivial ≫
      CommRingCat.ofHom (originStalkHom k) = CommRingCat.ofHom (originEndSections k) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    rw [specMap_originEndSections, ← specMap_originStalkHom, Category.assoc,
      Scheme.fromSpecStalk_toSpecΓ]
    rfl
  exact congr($h a)

/-- The map from the local ring at the origin to the end field is injective: the local ring is
a localization of the ring of global sections, on which the map is injective. -/
theorem originStalkHom_injective : Function.Injective (originStalkHom k) := by
  let x : (⊤ : (affineLine k).Opens) := ⟨originPoint k, trivial⟩
  let _ : Algebra Γ(affineLine k, ⊤) ((affineLine k).presheaf.stalk (originPoint k)) :=
    TopCat.Presheaf.algebra_section_stalk (affineLine k).presheaf x
  have := (isAffineOpen_top (affineLine k)).isLocalization_stalk x
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj
    ((isAffineOpen_top (affineLine k)).primeIdealOf x).asIdeal.primeCompl f
  have h' := congrArg (originStalkHom k) h
  rw [map_mul, hf, zero_mul] at h'
  have ha : originEndSections k a = 0 := by
    rw [← originStalkHom_germ]
    exact h'.symm
  have ha0 : a = 0 := originEndSections_injective k (ha.trans (map_zero _).symm)
  rw [ha0, map_zero] at h
  have hu := IsLocalization.map_units ((affineLine k).presheaf.stalk (originPoint k)) s
  exact (hu.mul_left_eq_zero).mp h

/-- **The function field in the end field at `0`.** The embedding of the function field
`K(A)` of the affine line into the end field `endField k` at `0`: the extension to fractions of
the map of the local ring at the origin through the end ring. -/
def originFunctionFieldHom : (affineLine k).functionField →+* endField k :=
  IsFractionRing.lift (originStalkHom_injective k)

/-- On the local ring at the origin, `originFunctionFieldHom k` is `originStalkHom k`. -/
theorem originFunctionFieldHom_algebraMap (f : (affineLine k).presheaf.stalk (originPoint k)) :
    originFunctionFieldHom k (algebraMap _ _ f) = originStalkHom k f :=
  IsFractionRing.lift_algebraMap _ _

/-- `originFunctionFieldHom k` extends `originStalkHom k`. -/
theorem originFunctionFieldHom_comp_algebraMap :
    (originFunctionFieldHom k).comp
        (algebraMap ((affineLine k).presheaf.stalk (originPoint k)) _) = originStalkHom k :=
  RingHom.ext (originFunctionFieldHom_algebraMap k)

/-- The point of the end field through the generic point of `𝔾_m` is the punctured end trait at
`0`. -/
theorem specMap_originFunctionFieldHom_comp_curveGenericPoint :
    Spec.map (CommRingCat.ofHom (originFunctionFieldHom k)) ≫
        curveGenericPoint (affineLine k) (gmOpen k) = puncturedEndToGm k .zero := by
  rw [← cancel_mono (gmOpen k).ι, Category.assoc, curveGenericPoint,
    Scheme.Opens.fromSpecStalkOfMem_ι, puncturedEndToGm, IsOpenImmersion.lift_fac,
    specMap_comp_fromSpecStalk_genericPoint _ (originPoint k),
    originFunctionFieldHom_comp_algebraMap, specMap_originStalkHom]

/-- The rational point `0` of the affine line is the origin. -/
theorem fourierPoint_zero : fourierPoint k 0 = originPoint k := by
  apply eq_endTraitToChart_zero_of_not_mem_basicOpen k
  intro h
  have h' : IsLocalRing.closedPoint k ∈
      (rationalPointHom k 0) ⁻¹ᵁ (affineLine k).basicOpen (lineCoordinate k) := h
  rw [Scheme.preimage_basicOpen_top, rationalPointHom, AffineSpace.homOfVector_appTop_coord,
    map_zero, Scheme.basicOpen_zero] at h'
  exact h'

/-- The image of the function field in the end field contains the rational functions. -/
theorem exists_originFunctionFieldHom_eq (f : RatFunc k) :
    ∃ x : (affineLine k).functionField,
      originFunctionFieldHom k x = algebraMap (RatFunc k) (endField k) f := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) f
  let g : k[X] → (affineLine k).functionField := fun r ↦
    algebraMap ((affineLine k).presheaf.stalk (originPoint k)) _
      ((affineLine k).presheaf.germ ⊤ (originPoint k) trivial ((lineSectionsEquiv k).symm r))
  have hg : ∀ r, originFunctionFieldHom k (g r) =
      algebraMap (RatFunc k) (endField k) (algebraMap k[X] (RatFunc k) r) := by
    intro r
    rw [originFunctionFieldHom_algebraMap, originStalkHom_germ, originEndSections]
    change originEndEval k ((lineSectionsEquiv k) ((lineSectionsEquiv k).symm r)) = _
    rw [RingEquiv.apply_symm_apply, originEndEval_eq, RingHom.comp_apply]
  refine ⟨g p / g q, ?_⟩
  rw [map_div₀, hg, hg, map_div₀]

end Stalk

end Langlands.Henniart.Laumon
