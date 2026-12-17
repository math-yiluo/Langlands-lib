import Langlands.AlgebraicGeometry.GenericPointAvoidance
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.FiberwiseFlatness
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Langlands.AlgebraicGeometry.SmoothReducedBase
import StacksFrontier.Topology.Dimension.SpecializingSurjection
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Flatness of a simultaneous normalization over the smooth curve -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {k : Type u} [Field k] {X Y Z S : Scheme.{u}}

/-- Each local ring of a smooth integral curve over a field is a Dedekind domain. -/
lemma dedekind_stalk (p : X ⟶ Spec (.of k)) [Smooth p] [IsIntegral X]
    (hd : topologicalKrullDim X ≤ 1) (x : X) : IsDedekindDomain (X.presheaf.stalk x) := by
  have := isRegularLocalRing_stalk_of_smooth_over_field p x
  have hi := isIntegrallyClosed_of_isRegularLocalRing (X.presheaf.stalk x)
  have hk : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one]
    exact (Stacks.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
      X x).trans hd
  have h1 : Ring.DimensionLEOne (X.presheaf.stalk x) :=
    ⟨fun {P} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hk P⟩
  exact { hi, h1 with }

/-- Nonzero germs on an integral base act without torsion if every component dominates it. -/
lemma stalkMap_mul_eq_zero (f : Z ⟶ X) [IsReduced Z] [IsIntegral X]
    (hg : Set.MapsTo f (genericPoints Z) (genericPoints X)) (z : Z)
    (a : X.presheaf.stalk (f z)) (b : Z.presheaf.stalk z) (hab : f.stalkMap z a * b = 0) :
    a = 0 ∨ b = 0 := by
  refine or_iff_not_imp_right.mpr fun hb => ?_
  obtain ⟨η, hη, hs, hb'⟩ := exists_genericPoint_stalkSpecializes_ne_zero z hb
  by_contra ha
  have hf := isField_stalk_of_closure_mem_irreducibleComponents X (f η) (hg hη)
  have ha' : X.presheaf.stalkSpecializes (f.base.hom.map_specializes hs) a ≠ 0 :=
    fun h => ha ((map_eq_zero_iff _ (stalkSpecializes_injective_of_isIntegral _)).mp h)
  have hu := (isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel ha')).map (f.stalkMap η).hom
  apply hb'
  apply hu.mul_right_eq_zero.mp
  rw [Scheme.Hom.stalkSpecializes_stalkMap_apply f η z hs a, ← map_mul, hab, map_zero]

/-- Over a smooth integral curve, a birational modification with reduced source
preserves flatness of a cover. -/
theorem flat_of_birational (p : X ⟶ Spec (.of k)) [Smooth p] [IsIntegral X]
    (hd : topologicalKrullDim X ≤ 1) (q : Y ⟶ X) [Flat q] (ξ : Z ⟶ Y)
    [IsReduced Z] (hξ : IsBirational ξ) : Flat (ξ ≫ q) := by
  have hg : Set.MapsTo (ξ ≫ q) (genericPoints Z) (genericPoints X) :=
    fun _ hz => GenericPointAvoidance.mem_genericPoints_of_generalizingMap
      (Flat.generalizingMap q) (hξ.bijOn.mapsTo hz)
  rw [Flat.iff_flat_stalkMap]
  intro z
  have := dedekind_stalk p hd ((ξ ≫ q) z)
  let := ((ξ ≫ q).stalkMap z).hom.toAlgebra
  have : Module.IsTorsionFree (X.presheaf.stalk ((ξ ≫ q) z)) (Z.presheaf.stalk z) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a b hab => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hab
    exact stalkMap_mul_eq_zero _ hg z a b hab
  exact (inferInstance : Module.Flat (X.presheaf.stalk ((ξ ≫ q) z)) (Z.presheaf.stalk z))

variable {T : Scheme.{u}}

/-- The map of families induced by a morphism to the total space. -/
def familyMap (p : X ⟶ S) (q : Y ⟶ X) : Over.mk (q ≫ p) ⟶ Over.mk p :=
  Over.homMk q rfl

lemma familyMap_pullback (p : X ⟶ S) (q : Y ⟶ X) (t : T ⟶ S) :
    ((Over.pullback t).map (familyMap p q)).left = normalizationBaseChange p q t := by
  apply pullback.hom_ext <;> simp [familyMap, normalizationBaseChange]

lemma baseChange_square (p : X ⟶ S) (q : Y ⟶ X) (t : T ⟶ S) :
    IsPullback (pullback.fst (q ≫ p) t) (normalizationBaseChange p q t) q
      (pullback.fst p t) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback p t)
  · rw [show normalizationBaseChange p q t ≫ pullback.snd p t = pullback.snd (q ≫ p) t by
      simp [normalizationBaseChange]]
    exact .of_hasPullback _ _
  · simp [normalizationBaseChange]

/-- A simultaneous normalization above a flat surjective cover of a smooth family
with geometrically integral fibres is flat over that family. -/
theorem flat_of_simultaneous {p : X ⟶ S} {q : Y ⟶ X} {ξ : Z ⟶ Y}
    [Smooth p] [GeometricallyIntegral p] [Flat q] [Surjective q]
    (hy : IsReducedCurveFamily (q ≫ p)) (hξ : IsSimultaneousNormalization (q ≫ p) ξ) :
    Flat (ξ ≫ q) := by
  have : Smooth (ξ ≫ q ≫ p) := hξ.2.2.2.1
  refine fiberwiseFlatness S (Over.mk (ξ ≫ q ≫ p)) (Over.mk p)
    (familyMap (q ≫ p) ξ ≫ familyMap p q) (inferInstanceAs (Flat (ξ ≫ q ≫ p)))
    (inferInstanceAs (LocallyOfFinitePresentation (ξ ≫ q ≫ p)))
    (inferInstanceAs (LocallyOfFiniteType p)) ?_
  intro s
  let t := S.fromSpecResidueField s
  have hξ' := (simultaneousNormalizationFibers _ _ _ _ _ hy hξ).2.1 _ t
  have hq' : Flat (normalizationBaseChange p q t) :=
    MorphismProperty.of_isPullback (baseChange_square p q t) inferInstance
  have hs : Surjective (normalizationBaseChange p q t) :=
    MorphismProperty.of_isPullback (baseChange_square p q t) inferInstance
  have hd : topologicalKrullDim (p.fiber s) ≤ 1 :=
    (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      _ (normalizationBaseChange p q t).continuous (normalizationBaseChange p q t).surjective
      (.inr (Flat.generalizingMap _))).trans (hy.2.2 s).2.le
  have : IsIntegral (pullback p t) := inferInstanceAs (IsIntegral (p.fiber s))
  have : IsReduced (pullback (ξ ≫ q ≫ p) t) :=
    SmoothReducedBase.isReduced_of_smooth_of_isReduced (pullback.snd (ξ ≫ q ≫ p) t)
  rw [Functor.map_comp, Over.comp_left, familyMap_pullback, familyMap_pullback]
  exact flat_of_birational (k := S.residueField s) (X := pullback p t)
    (Y := pullback (q ≫ p) t) (Z := pullback (ξ ≫ q ≫ p) t) (pullback.snd p t) hd
    (normalizationBaseChange p q t) (normalizationBaseChange (q ≫ p) ξ t) hξ'.2.1

end Langlands.AlgebraicGeometry.NormalizationModuli
