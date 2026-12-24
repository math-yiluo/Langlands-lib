import Langlands.Endoscopy.Weighted.FacetLeviFixes
import Langlands.Endoscopy.Weighted.FacetExtension
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Full fixers under a chart restriction and in rational Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G}

local notation "K" => SeparableClosure F

namespace Chart

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_map {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (z : rationalPoints G) :
    AffineWeil.sectionsCoeffEquiv F H (rationalPoints.map f z) =
      AffineWeil.sectionsCoeffEquiv F G z ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [rationalPoints.map_apply, AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

/-- A morphism of charts intertwines the geometric adjoint actions of
rational points on the geometric Lie algebras. -/
theorem targetMapLinear_geometricAdjoint (l : L.G ⟶ C.G) (g : rationalPoints L.G)
    (X : Additive (lieKernel L.G K)) :
    Lie.targetMapLinear l K (L.geometricAdjoint g X) =
      C.geometricAdjoint (rationalPoints.map l g) (Lie.targetMapLinear l K X) := by
  simp only [geometricAdjoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [SplitExistence.targetMapLinear_adjoint, sectionsCoeffEquiv_map]
  congr 2

/-- The valuation height of an image point, on a rational character of the
target, is the valuation height of the point on the restricted character. -/
theorem valuationHeight_map (l : L.G ⟶ C.G) (g : rationalPoints L.G)
    (χ : rationalCharacters C.G) :
    valuationHeight C.G (rationalPoints.map l g) χ =
      valuationHeight L.G g (characterRestrict l χ) := by
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, Plancherel.rationalCharacterValuation_characterRestrict]

/-- The image of a fixer of a position fixes the position in the target
chart as soon as its adjoint action preserves the target split bounds. -/
theorem fixes_map_of_bounds {v : ToralPoint D ℚ} {g : rationalPoints L.G} (hg : L.Fixes v g)
    (hb : ∀ d X, C.splitBound v d (C.geometricAdjoint (rationalPoints.map l g) X) ↔
      C.splitBound v d X) :
    C.Fixes v (rationalPoints.map l g) := by
  refine (C.fixes_iff v _).mpr ⟨AddMonoidHom.ext fun χ => ?_, hb⟩
  rw [valuationHeight_map, hg.1]
  rfl

namespace Restricts

variable (hl : C.Restricts L s l)
include hl

/-- The target coordinates of an image vector: the same toral part and the
root coordinates extended by zero. -/
theorem expand_symm (X : Additive (lieKernel L.G K)) :
    C.expand.symm (Lie.targetMapLinear l K X) =
      ((L.expand.symm X).1, insertRoots s (L.expand.symm X).2) := by
  have h := hl.expand (L.expand.symm X).1 (L.expand.symm X).2
  rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
  rw [h, LinearEquiv.symm_apply_apply]

/-- A geometric Lie vector of the subgroup satisfies a split bound exactly
when its image does. -/
theorem splitBound_map_iff (v : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel L.G K)) :
    C.splitBound v d (Lie.targetMapLinear l K X) ↔ L.splitBound v d X := by
  unfold Chart.splitBound
  rw [hl.expand_symm]
  refine and_congr Iff.rfl ⟨fun h a => ?_, fun h a => ?_⟩
  · have e := h (Set.inclusion s a)
    simpa [insertRoots, rootDepth] using e
  · by_cases ha : a.val ∈ T
    · have e := h ⟨a.val, ha⟩
      simpa [insertRoots, rootDepth, ha] using e
    · simp [insertRoots, ha]

/-- A rational point of the subgroup whose image fixes a position fixes
the position for the chart of the subgroup. -/
theorem fixes_of_map {v : ToralPoint D ℚ} {g : rationalPoints L.G}
    (hg : C.Fixes v (rationalPoints.map l g)) : L.Fixes v g := by
  refine (L.fixes_iff v g).mpr ⟨?_, fun d X => ?_⟩
  · let _ : TopologicalSpace (rationalPoints L.G) := rationalPointTopology F L.G.X
    let _ : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
    have _ : IsClosedImmersion l.hom.hom.left := hl.closed
    have he : Topology.IsClosedEmbedding (rationalPoints.map l) :=
      isClosedEmbedding_rationalPointMap F l.hom.hom
    have hc := FixerTopology.isCompact_fixer
      BruhatTits.RationalPoints.adjointEntryBoundedness.{u} C v
    have hK := Plancherel.compactSubgroup_le_rationalCommonNormKernel L.G
      ((C.fixer v).comap (rationalPoints.map l)) (he.isCompact_preimage hc)
    exact (FixerTopology.valuationHeight_eq_zero_iff L.G g).mpr (hK hg)
  · rw [← hl.splitBound_map_iff, ← hl.splitBound_map_iff, targetMapLinear_geometricAdjoint]
    exact ((C.fixes_iff v _).mp hg).2 d _

end Restricts
end Chart

/-- In a rational Levi subgroup of a parabolic subgroup, a rational point
fixing a position for the chart of the Levi also fixes it for the chart of
the group. -/
def LeviInclusionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R T : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v →
    ∀ {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G},
    C.Realizes t → C.NormalizedBy W → C.Restricts L s l →
    (∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l) →
    ∀ g : rationalPoints L.G, L.Fixes v g → C.Fixes v (rationalPoints.map l g)

/-- The inclusion of full fixers into the Levi, together with the general
restriction of full fixers, gives the equivalence for inherited parabolics. -/
theorem leviFixes_of_leviInclusion (h : LeviInclusionStatement.{i,x,y,r,u}) :
    LeviFixesStatement.{i,x,y,r,u,w} := by
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v N hp hr _ _ hv Y J g
  exact ⟨h hp hr hv Y.realizes Y.words J.restricts
      ⟨J.Q.P, J.Q.p, J.Q.l, J.Q.parabolic, J.Q.levi, J.Q.inclusion⟩ g,
    J.restricts.fixes_of_map⟩

/-- Motion between rational positions in a subsystem, specialized to a
single position, gives the inclusion of full fixers into the Levi. -/
theorem leviInclusion_of_facetExtension (h : FacetExtensionStatement.{i,x,y,r,u}) :
    LeviInclusionStatement.{i,x,y,r,u} := by
  intro D I R T k _ _ F _ _ _ _ A B P W t v N hp hr hv C L s l hc hw hs _ g hg
  exact Chart.carries_self_iff.mp
    ((h hp hr W t hw hc s l hs v v hv hv g).mpr (Chart.carries_self_iff.mpr hg))

end Langlands.Endoscopy.Weighted.Facet
