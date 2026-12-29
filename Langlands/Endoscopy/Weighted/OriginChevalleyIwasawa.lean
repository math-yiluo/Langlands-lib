import Langlands.Geometry.Building.IwasawaDecompositionReduction
import Langlands.Geometry.Building.FullValidity.DatumTransport.RootSystem
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.DynamicRootOrderedProductProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Mathlib.RingTheory.Valuation.Basic

/-! # Iwasawa factorization from integral root elements in a split pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Geometry.Building Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 150000

variable {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {D : SplitExistence.ChevalleyData p.rootDatum p.base} {M : D.ChevGroup L}
  {v : AddValuation L (WithTop ℝ)} {U : Subgroup (rationalPoints G)}

/-- The subgroup contains all root points whose Chevalley parameter is integral. -/
def ContainsIntegralRoots (p : SplitPinning G) {D : SplitExistence.ChevalleyData p.rootDatum p.base}
    (M : D.ChevGroup L) (v : AddValuation L (WithTop ℝ)) (U : Subgroup (rationalPoints G)) : Prop :=
  ∀ j : p.rootIndex, ∀ s : L, 0 ≤ v s →
    (p.chevalleyRootCoordEquiv M j (.ofAdd s)).val ∈ U

namespace ContainsIntegralRoots

variable (hU : ContainsIntegralRoots p M v U)

private theorem root_index (p : SplitPinning G) {a : characterLattice p.torus}
    (ha : a ∈ relativeRoots p.inclusion) : ∃ j, p.rootDatum.root j = a := by
  rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at ha
  exact ha

/-- Choose a nonzero parameter in the same coset modulo integral parameters whose
inverse is integral. For an integral parameter one can use `1`. -/
private theorem adjust (v : AddValuation L (WithTop ℝ)) (s : L) :
    ∃ t : Lˣ, 0 ≤ v ((t⁻¹ : Lˣ) : L) ∧ 0 ≤ v (s - t.val) := by
  by_cases h : 0 ≤ v s
  · refine ⟨1, by simp, ?_⟩
    exact (le_min h v.map_one.ge).trans (v.map_sub s 1)
  · have hs : s ≠ 0 := fun h0 => h (by simp [h0])
    refine ⟨Units.mk0 s hs, ?_, by simp⟩
    change 0 ≤ v s⁻¹
    by_contra hn
    have hm : v s + v s⁻¹ ≤ v s + 0 := add_le_add le_rfl (not_le.mp hn).le
    rw [← v.map_mul, mul_inv_cancel₀ hs, v.map_one, add_zero] at hm
    exact h hm

include hU

/-- After a right correction in `U` a root point has a normalizing opposite
pair whose last factor belongs to `U`. -/
private theorem corrected_pair {a : characterLattice p.torus} (ha : a ∈ relativeRoots p.inclusion)
    {x : rationalPoints G} (hx : x ∈ rootGroupPoints p.inclusion a) :
    ∃ y ∈ rootGroupPoints p.inclusion a, y ≠ 1 ∧ y⁻¹ * x ∈ U ∧
      ∃ z ∈ U, RelativeRoot.IsOppositeFactorPair p.inclusion a y (z,z) := by
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  have : p.rootDatum.IsReduced := p.isReduced
  have : IsAffineHom M.H.X.hom := M.affine
  have : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  have : Smooth M.H.X.hom := M.smooth
  have : Mono M.t.hom.hom.left := M.isMaximalTorus.2.1.mono
  obtain ⟨j, rfl⟩ := root_index p ha
  let e := p.chevalleyRootCoordEquiv M j
  obtain ⟨s, hs⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨t, ht, hst⟩ := adjust v s.toAdd
  let y := e (Multiplicative.ofAdd t.val)
  refine ⟨y.val, y.property, ?_, ?_, ?_⟩
  · intro h
    have hy : y = e 1 := by rw [map_one]; exact Subtype.ext h
    exact t.ne_zero (congrArg Multiplicative.toAdd (e.injective hy))
  · have h := hU j _ hst
    rw [sub_eq_neg_add, ofAdd_add, ofAdd_neg, ofAdd_toAdd, map_mul, map_inv] at h
    change ((e (.ofAdd t.val))⁻¹ * e s).val ∈ U at h
    rwa [hs] at h
  · obtain ⟨ε, hp⟩ := M.exists_isOppositeFactorPair_rootPt j t
    have h := (DatumTransport.isOppositeFactorPair_transport_iff (p.chevalleyIso M).torusIso
      (p.chevalleyIso M).groupIso (p.chevalleyIso_square M) _ _ _).2 hp
    simp only [p.chevalleyIso_root, ← p.chevalleyRootCoordEquiv_apply] at h
    refine ⟨_, ?_, h⟩
    apply hU
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using ht

/-- Stability of the product of the minimal parabolic with `U` under a simple
reflection. The two representatives of the same reflection multiply into the
centralizer, which lies in the minimal parabolic. -/
private theorem simple_step (ν : cocharacterLattice p.torus) (hν : IsGenericCocharacter p.inclusion ν)
    [Mono p.inclusion.hom.hom.left] (hT : HasRelativeTitsSystem p.inclusion ν)
    {s : relativeWeylGroup p.inclusion} (hs : s ∈ simpleRelativeReflections p.inclusion ν)
    (n : normalizerPoints p.inclusion)
    (hn : QuotientGroup.mk' ((centralizerPoints p.inclusion).subgroupOf
      (normalizerPoints p.inclusion)) n = s)
    {b : rationalPoints G} (hb : b ∈ standardParabolicPoints p.inclusion ν ∅) :
    ∃ b' ∈ standardParabolicPoints p.inclusion ν ∅, ∃ c ∈ U, n.val * b = b' * c := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have hG := p.isConnectedReductive
  have hF := hasSimpleRootParabolicFactorization_of_statements relativeRootSystem
    standardParabolicEndpoints genericCentralizer RelativeRoot.dynamicRootOrderedProduct
    L G hG p.torus p.inclusion hi ν hν
  obtain ⟨a, ha, has⟩ := hs
  obtain ⟨b', hb', x, hx, rfl⟩ := hF a ha s has b hb
  obtain ⟨y, hy, hy1, hyx, z, hz, hp⟩ := hU.corrected_pair has.mem_relativeRoots hx
  let m : normalizerPoints p.inclusion := ⟨z * y * z, hp.2.2⟩
  have hR := rootRankOneFactorization L G hG p.torus p.inclusion hi
  have hm : IsRelativeReflection p.inclusion a (QuotientGroup.mk m) :=
    ((hR a has.mem_relativeRoots y hy hy1).2 (z,z) hp).2.2.1
  let π := QuotientGroup.mk' ((centralizerPoints p.inclusion).subgroupOf (normalizerPoints p.inclusion))
  have hms : π m = s := (hT.existsUnique_isRelativeReflection ha).unique hm has
  have hnm : n.val * (z * y * z) ∈ standardParabolicPoints p.inclusion ν ∅ := by
    have hker : n * m ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, hms, show π n = s from hn]
      exact hT.isTitsSystem.mul_self s ⟨a, ha, has⟩
    exact Subgroup.mem_subgroupOf.mp (hT.isTitsSystem.ker_eq.le hker)
  have hneg : weylAction p.inclusion n a = -a := by
    have hr : IsRelativeReflection p.inclusion a (QuotientGroup.mk n) := by
      rw [← hn] at has
      exact has
    have hself := congrArg Subtype.val hr.relativeWeylAction_apply_self
    change toRat (weylAction p.inclusion n a) = -toRat a at hself
    apply p.isSplitTorus.character_toRat_injective
    simpa only [map_neg] using hself
  have hz' : n.val * z⁻¹ * n.val⁻¹ ∈ standardParabolicPoints p.inclusion ν ∅ := by
    have hconj := conj_mem_rootGroupPoints n (a := -a)
      ((rootGroupPoints p.inclusion (-a)).inv_mem (show z ∈ rootGroupPoints p.inclusion (-a) from hp.1))
    rw [map_neg, hneg, neg_neg] at hconj
    rw [standardParabolicPoints, (standardParabolicEndpoints L G hG p.torus p.inclusion hi ν hν).1]
    exact Dynamic.unipotent_le_parabolic _ _
      (RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion ν ha.1.2 _ hconj)
  refine ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (hb' n hn) hz') hnm,
    _, U.mul_mem (U.inv_mem hz) hyx, ?_⟩
  group

/-- The product of the minimal parabolic with `U` covers the rational points. -/
theorem parabolic_mul (ν : cocharacterLattice p.torus) (hν : IsGenericCocharacter p.inclusion ν)
    (g : rationalPoints G) :
    ∃ b ∈ standardParabolicPoints p.inclusion ν ∅, ∃ c ∈ U, g = b * c := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have : Mono p.inclusion.hom.hom.left := hi.isSplitSubtorus.mono
  have hT := relativeTitsSystem L G p.isConnectedReductive p.torus p.inclusion hi ν hν
  refine hT.isTitsSystem.mem_of_stable (X := {x | ∃ b ∈ standardParabolicPoints p.inclusion ν ∅,
    ∃ c ∈ U, x = b * c}) ?_ ?_ ?_ g
  · exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  · rintro b hb _ ⟨b', hb', c, hc, rfl⟩
    exact ⟨b * b', Subgroup.mul_mem _ hb hb', c, hc, by rw [mul_assoc]⟩
  · rintro s hs n hn _ ⟨b, hb, c, hc, rfl⟩
    obtain ⟨b', hb', d, hd, h⟩ := hU.simple_step ν hν hT hs n hn hb
    exact ⟨b', hb', d * c, U.mul_mem hd hc, by rw [← mul_assoc, h, mul_assoc]⟩

/-- Torus times ordered root elements times `U`, in any prescribed order of
the distinct positive roots. -/
theorem ordered (ν : cocharacterLattice p.torus) (hν : IsGenericCocharacter p.inclusion ν)
    {n : ℕ} (a : Fin n → characterLattice p.torus) (hinj : Function.Injective a)
    (hrange : Set.range a = RelativeRoot.indivisiblePositiveRoots p.inclusion ν)
    (g : rationalPoints G) :
    ∃ t : rationalPoints p.torus.toGrp, ∃ f : Fin n → rationalPoints G,
      (∀ i, f i ∈ rootGroupPoints p.inclusion (a i)) ∧
        ∃ c ∈ U, g = rationalPoints.map p.inclusion t * (List.ofFn f).prod * c := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have hG := p.isConnectedReductive
  obtain ⟨b, hb, c, hc, rfl⟩ := hU.parabolic_mul ν hν g
  rw [standardParabolicPoints, (standardParabolicEndpoints L G hG p.torus p.inclusion hi ν hν).1] at hb
  obtain ⟨z, hl⟩ := Dynamic.exists_hasLimit _ hb
  have hz : z ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier _ :=
    hl.mem_centralizer _
  have hv : z⁻¹ * b ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier _ := by
    have h := ((Dynamic.hasLimit_of_mem_centralizer _ hz).inv _).mul _ hl
    rwa [inv_mul_cancel] at h
  rw [genericCentralizer L G hG p.torus p.inclusion hi ν hν,
    maximalTorusCentralizer L G hG p.torus p.inclusion p.isMaximalTorus] at hz
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨f, hf, he⟩ := hasOrderedRootPointFactorization_of_statement
    RelativeRoot.dynamicRootOrderedProduct L G hG p.torus p.inclusion hi ν n a hinj hrange _ hv
  refine ⟨t, f, hf, c, hc, ?_⟩
  rw [← he, show rationalPoints.map p.inclusion t = z from ht, mul_inv_cancel_left]

end ContainsIntegralRoots
end Langlands.Endoscopy.Weighted.Facet
