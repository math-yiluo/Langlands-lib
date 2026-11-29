import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.Picard.FieldCubeOpenParameters
import Langlands.AlgebraicGeometry.Picard.DisjointOpenCoverClasses
import Langlands.AlgebraicGeometry.SmoothPointedGeometricConnectedness
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity

/-! # Line-bundle classes of inverse translations over an algebraically closed field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointTopology
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme

open FieldCubeParameter

local notation "pullClass" => LineBundle.pullbackHom pullbackTensorComparisonIsIso

private def translationFamily {S : Scheme.{u}} (G : GroupScheme S) {A B X : Over S}
    (i : A ⟶ G.X) (j : B ⟶ G.X) (v : X ⟶ G.X) :
    A ⨯ (B ⨯ X) ⟶ G.X :=
  (prod.snd ≫ prod.snd ≫ v) * ((prod.fst ≫ i) * (prod.snd ≫ prod.fst ≫ j))

private theorem parameterFibre_translationFamily {S : Scheme.{u}} (G : GroupScheme S)
    {A B X : Over S} (i : A ⟶ G.X) (j : B ⟶ G.X) (v : X ⟶ G.X)
    (a : Over.mk (𝟙 S) ⟶ A) (b : Over.mk (𝟙 S) ⟶ B) :
    parameterFibre A B X a b ≫ translationFamily G i j v =
      v ≫ (GrpObj.mulRight ((a ≫ i) * (b ≫ j))).hom := by
  let w := parameterFibre A B X a b
  have ht : Over.mkIdTerminal.from X = toUnit X := Over.mkIdTerminal.hom_ext _ _
  have hv : w ≫ prod.snd ≫ prod.snd ≫ v = v := by simp [w, parameterFibre]
  have ha : w ≫ prod.fst ≫ i = toUnit X ≫ a ≫ i := by simp [w, parameterFibre, ht]
  have hb : w ≫ prod.snd ≫ prod.fst ≫ j = toUnit X ≫ b ≫ j := by
    simp [w, parameterFibre, ht]
  change w ≫ ((prod.snd ≫ prod.snd ≫ v) * ((prod.fst ≫ i) * (prod.snd ≫ prod.fst ≫ j))) = _
  rw [MonObj.comp_mul, MonObj.comp_mul, hv, ha, hb]
  change v * ((toUnit X ≫ a ≫ i) * (toUnit X ≫ b ≫ j)) =
    v ≫ ((𝟙 G.X) * (toUnit G.X ≫ ((a ≫ i) * (b ≫ j))))
  rw [MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, MonObj.comp_mul]

/-- Inverse translations along a parameter scheme containing the unit give the
doubled class of the original bundle. The identity may be restricted to any
smooth geometrically connected pointed test scheme in the group. -/
theorem symmetricTranslationClass_of_algebraicallyClosed
    (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (A X : Over (Spec (CommRingCat.of k)))
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [IsIntegral A.left]
    [Smooth X.hom] [GeometricallyConnected X.hom]
    (i : A ⟶ G.X) (e a : RationalPoint k A) (he : e ≫ i = η[G.X])
    (v : X ⟶ G.X) (z : RationalPoint k X) (L : LineBundle G.X.left) :
    let c := LineBundle.isoClass pullbackTensorComparisonIsIso L
    pullClass (v ≫ (GrpObj.mulRight (a ≫ i)).hom).left c *
      pullClass (v ≫ (GrpObj.mulRight (a ≫ i)).inv).left c =
      pullClass v.left c ^ 2 := by
  let S := Spec (CommRingCat.of k)
  let j : A ⟶ G.X := i ≫ ι[G.X]
  let m := translationFamily G i j v
  let c := LineBundle.isoClass pullbackTensorComparisonIsIso L
  let F (s : RationalPoint k G.X) := pullClass (v ≫ (GrpObj.mulRight s).hom).left c
  have hF (p q : RationalPoint k A) :
      pullClass (parameterFibre A A X p q).left
        (LineBundle.isoClass pullbackTensorComparisonIsIso ((LineBundle.pullback m.left).obj L)) =
        F ((p ≫ i) * (q ≫ j)) :=
    LineBundle.pullbackHom_comp_eq pullbackTensorComparisonIsIso _ _
      (congrArg Over.Hom.left (parameterFibre_translationFamily G i j v p q)) c
  have h₁ : η[G.X] = (1 : RationalPoint k G.X) := by
    change η[G.X] = (1 : (𝟙_ (Over S)) ⟶ G.X)
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have hei : e ≫ i = (1 : RationalPoint k G.X) := he.trans h₁
  have hq (p : RationalPoint k A) : p ≫ j = (p ≫ i)⁻¹ :=
    (Category.assoc p i (ι[G.X])).symm
  have h := parameterFibreClass_div_eq_of_algebraicallyClosed k A A X e a e a z
    ((LineBundle.pullback m.left).obj L)
  have h' : F ((a ≫ i) * (a ≫ j)) / F ((e ≫ i) * (a ≫ j)) =
      F ((a ≫ i) * (e ≫ j)) / F ((e ≫ i) * (e ≫ j)) := by
    simpa only [hF] using h
  simp only [hq, hei, mul_inv_cancel, one_mul, inv_one, mul_one] at h'
  have hmul := div_eq_div_iff_mul_eq_mul.mp h'
  have hunit : F (1 : RationalPoint k G.X) = pullClass v.left c := by
    dsimp only [F]
    rw [← h₁, GrpObj.mulRight_one, Iso.refl_hom, Category.comp_id]
  have hinv : (GrpObj.mulRight ((a ≫ i)⁻¹)).hom = (GrpObj.mulRight (a ≫ i)).inv := by
    rw [Hom.inv_def]
    rfl
  rw [hunit] at hmul
  change _ = pullClass v.left c ^ 2
  rw [pow_two]
  simpa only [F, hinv] using hmul.symm

/-- The same class identity holds on an arbitrary quasi-compact smooth test
scheme over an algebraically closed field. Its integral open components have
rational points, so the pointed identity applies to each component. -/
theorem symmetricTranslationClass_of_algebraicallyClosed_of_quasiCompact
    (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (A X : Over (Spec (CommRingCat.of k)))
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [IsIntegral A.left]
    [Smooth X.hom] [QuasiCompact X.hom]
    (i : A ⟶ G.X) (e a : RationalPoint k A) (he : e ≫ i = η[G.X])
    (v : X ⟶ G.X) (L : LineBundle G.X.left) :
    let c := LineBundle.isoClass pullbackTensorComparisonIsIso L
    pullClass (v ≫ (GrpObj.mulRight (a ≫ i)).hom).left c *
      pullClass (v ≫ (GrpObj.mulRight (a ≫ i)).inv).left c =
      pullClass v.left c ^ 2 := by
  dsimp only
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  let hX := Langlands.AlgebraicGeometry.smoothDomainStalks k X.left X.hom inferInstance
  let U := Langlands.AlgebraicGeometry.integralComponentOpen X.left hX
  apply LineBundle.isoClass_eq_of_disjoint_openCover U
    (LineBundle.isOpenCover_integralComponentOpen hX) (LineBundle.pairwiseDisjoint_integralComponentOpen hX)
  intro C
  let W := Over.mk ((U C).ι ≫ X.hom)
  let j : W ⟶ X := Over.homMk (U C).ι rfl
  have : IsIntegral W.left :=
    Langlands.AlgebraicGeometry.isIntegral_integralComponentOpen X.left hX C
  have : Smooth W.hom := inferInstanceAs (Smooth ((U C).ι ≫ X.hom))
  have hd := hasDenseRationalPoints_of_smooth_of_isSepClosed k W
  obtain ⟨w, hw⟩ := hd.nonempty
  obtain ⟨z, _⟩ := Set.mem_iUnion.mp hw
  have : GeometricallyConnected W.hom :=
    Langlands.AlgebraicGeometry.geometricallyConnected_of_smooth_connected_section
      W.hom z.left (Over.w z)
  have h := symmetricTranslationClass_of_algebraicallyClosed k G A W i e a he (j ≫ v) z L
  simpa only [map_mul, map_pow, LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso,
    Over.comp_left, Category.assoc, j, Over.homMk_left, W, Over.mk_left] using h

end Langlands.GroupScheme
