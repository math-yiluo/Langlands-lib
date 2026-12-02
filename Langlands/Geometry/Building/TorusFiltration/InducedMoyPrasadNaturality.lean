import Langlands.Geometry.Building.TorusFiltration.GeometricTorusDifference
import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadNaturalityStatement

/-! # Geometric character representatives of the induced comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped NNReal CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsInducedTorus T)

omit [IsAffine T.X.left] in
private theorem isInducedTorus_of_iso_into (h : IsInducedTorus T)
    {U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} (e : T ≅ U) :
    IsInducedTorus U :=
  IsInducedTorus.of_iso (U := T)
    { hom := CommGroupScheme.groupHom e.inv
      inv := CommGroupScheme.groupHom e.hom
      hom_inv_id := congrArg CommGroupScheme.groupHom e.inv_hom_id
      inv_hom_id := congrArg CommGroupScheme.groupHom e.hom_inv_id } h

section Weil

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "B" => (∀ i, E i)

private local instance factorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (factorAlgebra F E i)
private local instance factorSMul : ∀ i, SMul K (E i) :=
  fun i => (factorAlgebra F E i).toSMul
private local instance coefficientAlgebra : Algebra K B := Pi.algebra _ _
private local instance coefficientModule : Module K B := @Algebra.toModule _ _ _ _
  (coefficientAlgebra F E)
private local instance coefficientSMul : SMul K B := (coefficientAlgebra F E).toSMul
private local instance coefficientFinite : Module.Finite K B := Module.Finite.pi
private local instance coefficientProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B

private local instance coefficientAffine : IsAffine (W).X.left := by
  change IsAffine (Spec _)
  infer_instance

private local instance coefficientPointsComm : IsMulCommutative (rationalPoints (W).toGrp) :=
  (isCommMonObj_iff_isMulCommutative _).mp (WeilGm.isCommMonObj (CommRingCat.of K) B) _

open InducedTorusShallow

/-- The comparison for a chosen Weil presentation has a representative
satisfying the geometric character relation. -/
theorem minimalCongruentMoyPrasadOfWeilIso_characterRepresentative
    (hW : IsInducedTorus W) (e : T ≅ W) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (g : minimalCongruentPoints F T hT.isTorus r) :
    ∃ X : minimalCongruentLie F T hT.isTorus r,
      minimalCongruentMoyPrasadOfWeilIso F T hT E e r s hr hrs hs (QuotientGroup.mk g) =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) ∧
      TorusMoyPrasadCharacterRelation F T s g.val X.val := by
  let p := minimalCongruentPointsMap F hT.isTorus hW.isTorus e.hom r g
  let Y := minimalCongruentWeilDifference F E hW r hr p
  let f := CommGroupScheme.groupHom e.inv
  let X : minimalCongruentLie F T hT.isTorus r := ⟨GenericLie.map O f Y.val,
    map_minimalCongruentLie_le F W hW.isTorus hT.isTorus e.inv r
      (Submodule.mem_map_of_mem Y.property)⟩
  refine ⟨X, ?_, ?_⟩
  · let eLie : minimalCongruentLieQuotient F W hW.isTorus r s ≃ₗ[O]
        minimalCongruentLieQuotient F T hT.isTorus r s :=
      minimalCongruentLieQuotientEquiv F hW.isTorus hT.isTorus e.symm r s
    change eLie.toAddEquiv.toMultiplicative
      (minimalCongruentMoyPrasadOfWeil F E hW r s hr hrs hs (QuotientGroup.mk p)) = _
    have h := minimalCongruentMoyPrasadOfWeil_mk F E hW r s hr hrs hs p
    exact congrArg eLie.toAddEquiv.toMultiplicative h
  · have h := (minimalCongruentWeilDifference_characterRelation F E hW hr hs p).map F W e.inv
    have hg : rationalPoints.map f p.val = g.val := by
      change (g.val ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫
        (CommGroupScheme.groupHom e.inv).hom.hom = g.val
      rw [← comp_groupHom_comp, e.hom_inv_id]
      change g.val ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom = g.val
      rw [Grp.id_hom_hom, Category.comp_id]
    change TorusMoyPrasadCharacterRelation F T s (rationalPoints.map f p.val) X.val at h
    rwa [hg] at h

private theorem sub_mem_minimalCongruentLie_of_weil_iso
    (hW : IsInducedTorus W) (e : T ≅ W) {s : ℝ≥0} (hs : 0 < s)
    (g : rationalPoints T.toGrp) (X Y : GenericLie O T.toGrp)
    (hX : TorusMoyPrasadCharacterRelation F T s g X)
    (hY : TorusMoyPrasadCharacterRelation F T s g Y) :
    X - Y ∈ minimalCongruentLie F T hT.isTorus s := by
  let f := CommGroupScheme.groupHom e.hom
  let u := CommGroupScheme.groupHom e.inv
  have h := sub_mem_minimalCongruentLie_of_characterRelation F E hW hs (rationalPoints.map f g)
    (GenericLie.map O f X) (GenericLie.map O f Y) (hX.map F T e.hom) (hY.map F T e.hom)
  have h' : GenericLie.map O f (X - Y) ∈ minimalCongruentLie F W hW.isTorus s := by
    rw [map_sub]
    exact h
  have h'' := map_minimalCongruentLie_le F W hW.isTorus hT.isTorus e.inv s
    (Submodule.mem_map_of_mem h')
  change GenericLie.map O u (GenericLie.map O f (X - Y)) ∈
    minimalCongruentLie F T hT.isTorus s at h''
  have hu : f ≫ u = 𝟙 T.toGrp := congrArg CommGroupScheme.groupHom e.hom_inv_id
  rwa [← GenericLie.map_comp, hu, GenericLie.map_id] at h''

end Weil

set_option maxHeartbeats 300000 in
/-- The induced comparison is represented by a tangent satisfying the
geometric character relation. -/
theorem minimalCongruentMoyPrasadOfInduced_characterRepresentative {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (g : minimalCongruentPoints F T hT.isTorus r) :
    ∃ X : minimalCongruentLie F T hT.isTorus r,
      minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs (QuotientGroup.mk g) =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) ∧
      TorusMoyPrasadCharacterRelation F T s g.val X.val := by
  let p : InducedWeilPresentation F T := Classical.choice (nonemptyInducedWeilPresentation F T hT)
  have hp := minimalCongruentMoyPrasadOfWeilIso_characterRepresentative F T hT p.E
    (isInducedTorus_of_iso_into F T hT p.iso) p.iso hr hrs hs g
  obtain ⟨X, hX, hχ⟩ := hp
  refine ⟨X, ?_, hχ⟩
  have he :
      minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs =
        minimalCongruentMoyPrasadOfWeilIso F T hT p.E p.iso r s hr hrs hs := rfl
  exact (congrArg (fun e => e (QuotientGroup.mk g)) he).trans hX

/-- On an induced torus, the character relation determines the tangent
representative modulo the depth-`s` Lie lattice. -/
theorem sub_mem_minimalCongruentLie_of_induced_characterRelation {s : ℝ≥0} (hs : 0 < s)
    (g : rationalPoints T.toGrp) (X Y : GenericLie O T.toGrp)
    (hX : TorusMoyPrasadCharacterRelation F T s g X)
    (hY : TorusMoyPrasadCharacterRelation F T s g Y) :
    X - Y ∈ minimalCongruentLie F T hT.isTorus s := by
  let p := Classical.choice (nonemptyInducedWeilPresentation F T hT)
  exact sub_mem_minimalCongruentLie_of_weil_iso F T hT p.E
    (isInducedTorus_of_iso_into F T hT p.iso) p.iso hs g X Y hX hY

private theorem lieQuotient_mk_eq_of_characterRelation {r s : ℝ≥0} (hs : 0 < s)
    (g : rationalPoints T.toGrp) (X Y : minimalCongruentLie F T hT.isTorus r)
    (hX : TorusMoyPrasadCharacterRelation F T s g X.val)
    (hY : TorusMoyPrasadCharacterRelation F T s g Y.val) :
    (Submodule.Quotient.mk X : minimalCongruentLieQuotient F T hT.isTorus r s) =
      Submodule.Quotient.mk Y := by
  rw [Submodule.Quotient.eq]
  exact sub_mem_minimalCongruentLie_of_induced_characterRelation F T hT hs g X.val Y.val hX hY

variable {U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffine U.X.left] (hU : IsInducedTorus U)

/-- The induced comparison commutes with the point and Lie quotient maps. -/
theorem minimalCongruentMoyPrasadOfInduced_natural
    (f : T ⟶ U) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (q : minimalCongruentQuotient F T hT.isTorus r s) :
    minimalCongruentMoyPrasadOfInduced F U hU r s hr hrs hs
      (minimalCongruentQuotientMap F hT.isTorus hU.isTorus f r s q) =
    Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT.isTorus hU.isTorus f r s
      ((minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs q).toAdd)) := by
  refine QuotientGroup.induction_on q fun g => ?_
  let y := minimalCongruentPointsMap F hT.isTorus hU.isTorus f r g
  obtain ⟨X, hX, hcX⟩ := minimalCongruentMoyPrasadOfInduced_characterRepresentative
    F T hT hr hrs hs g
  obtain ⟨Y, hY, hcY⟩ := minimalCongruentMoyPrasadOfInduced_characterRepresentative
    F U hU hr hrs hs y
  let Z : minimalCongruentLie F U hU.isTorus r :=
    ⟨GenericLie.map O (CommGroupScheme.groupHom f) X.val,
      map_minimalCongruentLie_le F T hT.isTorus hU.isTorus f r
        (Submodule.mem_map_of_mem X.property)⟩
  have hcZ : TorusMoyPrasadCharacterRelation F U s y.val Z.val := hcX.map F T f
  have hq := lieQuotient_mk_eq_of_characterRelation F U hU (hr.trans_le hrs) y.val Y Z hcY hcZ
  change minimalCongruentMoyPrasadOfInduced F U hU r s hr hrs hs (QuotientGroup.mk y) =
    Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT.isTorus hU.isTorus f r s
      ((minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs (QuotientGroup.mk g)).toAdd))
  rw [hY, hX]
  exact congrArg Multiplicative.ofAdd hq

omit [IsAffine T.X.left] in
/-- Any embedded Weil presentation gives the same comparison on the
minimal congruent quotients. -/
theorem minimalCongruentMoyPrasadOfPresentation_eq
    (p : InducedWeilPresentation F T) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    minimalCongruentMoyPrasadOfWeilIso F T hT p.E p.iso r s hr hrs hs =
      minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs := by
  have : IsAffine T.X.left := hT.isAffine
  apply MulEquiv.ext
  intro q
  refine QuotientGroup.induction_on q fun g => ?_
  obtain ⟨X, hX, hcX⟩ := minimalCongruentMoyPrasadOfWeilIso_characterRepresentative F T hT p.E
    (isInducedTorus_of_iso_into F T hT p.iso) p.iso hr hrs hs g
  obtain ⟨Y, hY, hcY⟩ := minimalCongruentMoyPrasadOfInduced_characterRepresentative F T hT hr hrs hs g
  rw [hX, hY]
  exact congrArg Multiplicative.ofAdd
    (lieQuotient_mk_eq_of_characterRelation F T hT (hr.trans_le hrs) g.val X Y hcX hcY)

/-- The comparison of induced tori is independent of Weil presentation and
is natural for homomorphisms. -/
theorem inducedMoyPrasadNaturality : InducedMoyPrasadNaturalityStatement.{u} := by
  intro F _ _ _ _ T hT r s hr hrs hs
  have : IsAffine T.X.left := hT.isAffine
  refine ⟨fun p => minimalCongruentMoyPrasadOfPresentation_eq F T hT p hr hrs hs, ?_⟩
  intro U hU f
  have : IsAffine U.X.left := hU.isAffine
  intro q
  exact minimalCongruentMoyPrasadOfInduced_natural F T hT hU f hr hrs hs q

end Langlands.Geometry.Building
