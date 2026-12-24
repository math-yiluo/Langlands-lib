import Langlands.Endoscopy.CoTempered.PointChange
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Representation.Plancherel.DynamicOppositeCanonicalScalar
import Langlands.GroupScheme.Rational.ParabolicRootRadicals

/-! # A common compact subgroup and canonical series for rational flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

open scoped Pointwise
open BruhatTits
universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- One compact open subgroup for all the point parabolics at once. -/
structure FlagCompact where
  K : OpenSubgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  factors : Iwasawa.AlgebraicParabolicProducts K.toSubgroup

variable {G} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P U : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {n : U ⟶ P}
  (r : ParabolicRootPresentation p l a)

namespace FlagCompact

include r in
/-- The common compact subgroup may be chosen at a special vertex
of the maximal split torus in any one of the presentations. -/
theorem exists_of_presentation (hG : IsConnectedReductive G) : Nonempty (FlagCompact G) := by
  let : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  obtain ⟨D, x, Z, j, s, _, _, _, h, _, spec, _, prod, _⟩ :=
    SpecialCompact.jointSpecialCompactBasisExistence F G hG r.data.T r.data.i
      r.isCompatible.maximalSplit r.data.ν r.isCompatible.generic
  exact ⟨⟨⟨D.specialCompactSubgroup x, spec.2.1.2.1⟩, spec.2.1.1, prod.1⟩⟩

/-- Choose once, using the reference flag only. -/
def choose (r₀ : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G) : FlagCompact G :=
  Classical.choice (exists_of_presentation r₀ hG)

local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints
local notation "χ₀" => CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p
variable (C : FlagCompact G)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include r C in
theorem iwasawa (x : rationalPoints G) :
    ∃ y : pts(p), ∃ k : C.K, x = (y : rationalPoints G) * (k : rationalPoints G) := by
  have mem : x ∈ (Set.univ : Set (rationalPoints G)) := Set.mem_univ _
  rw [(C.factors P p r.isCompatible.parabolic).1] at mem
  obtain ⟨y, hy, k, hk, h⟩ := mem
  rw [SubgroupFunctor.rationalPoints_range]
  exact ⟨⟨y, hy⟩, ⟨k, hk⟩, h.symm⟩

include r in
theorem parabolic_closed : IsClosed (pts(p) : Set (rationalPoints G)) := by
  rw [r.parabolic_eq_splitComponentCocharacter]
  exact isClosed_dynamic_parabolic F G χ₀

variable [Smooth G.X.hom] (hn : LeviSubgroup.IsGeometricUnipotentRadical n)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include r hn in
theorem split : IsSemidirectDecomposition (pts(p)) (parabolicLeviPointSubgroup p l)
    (pts(n ≫ p)) := by
  change IsSemidirectDecomposition (pts(p)) (pts(l ≫ p)) (pts(n ≫ p))
  rw [r.parabolic_eq_splitComponentCocharacter, r.levi_eq_splitComponentCocharacter,
    r.range_comp_radical_eq hn]
  exact dynamic_isSemidirectDecomposition χ₀ (Over.mk (𝟙 _))

include r hn in
theorem radical_closed : IsClosed (pts(n ≫ p) : Set (rationalPoints G)) := by
  rw [r.range_comp_radical_eq hn]
  exact DynamicOppositeStandardIntertwining.radical_isClosed χ₀

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
private theorem transfer {Y Z W : Subgroup (rationalPoints G)}
    (hY : Y = (Dynamic.parabolic χ₀).rationalPoints)
    (hZ : Z = (Dynamic.centralizer χ₀).rationalPoints)
    (hW : W = (Dynamic.unipotent χ₀).rationalPoints)
    (d : IsSemidirectDecomposition Y Z W) : Continuous d.projection := by
  subst Y Z W
  exact continuous_dynamic_projection F G χ₀

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem projection : Continuous (split r hn).projection := by
  exact transfer r (congrArg SubgroupFunctor.rationalPoints r.parabolic_eq_splitComponentCocharacter)
    (congrArg SubgroupFunctor.rationalPoints r.levi_eq_splitComponentCocharacter)
    (congrArg SubgroupFunctor.rationalPoints (r.range_comp_radical_eq hn)) (split r hn)

variable [IsAffine M.X.left] {b : ℕ+} {k : ℕ}
  (δ : Index b k → rationalCharacters M) (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))

/-- The point series of a root presentation, using its intrinsic radical. -/
def series : Series.{u,v,0} (Parameters b k) C.K :=
  Valuations.pointSeries r δ (split r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
    (radical_closed r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
    C.K C.compact (parabolic_closed r) (iwasawa r C)
    (projection r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom) π

theorem series_parabolic : (series r C δ π).D.P = pts(p) := rfl

theorem series_levi : (series r C δ π).D.M = parabolicLeviPointSubgroup p l := rfl

include hn in
theorem series_radical : (series r C δ π).D.N = pts(n ≫ p) := by
  change pts(r.radicalHom ≫ p) = pts(n ≫ p)
  rw [r.range_comp_radical_eq r.leviSubgroup_isGeometricUnipotentRadical_radicalHom,
    r.range_comp_radical_eq hn]

theorem series_twist (x : Parameters b k) (m : parabolicLeviPointSubgroup p l) :
    (((series r C δ π).χ x).val m : ℂ) = Complex.exp
      (-(∑ j, x j * (((Valuations.orders r δ m).toAdd j) : ℂ)) *
        (Real.log (LocalField.residueCardinality F) : ℂ)) := rfl

end FlagCompact
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
