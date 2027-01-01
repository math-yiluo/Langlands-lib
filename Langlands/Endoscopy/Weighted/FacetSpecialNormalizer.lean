import Langlands.Endoscopy.Weighted.FacetRootReflection
import Langlands.Endoscopy.Weighted.FacetSplitFlat
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # Specialness for every maximal split torus of the chart apartment -/

noncomputable section
universe i x y r u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.Chart
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {v : ToralPoint D ℚ}
    {T S : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom S.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} {b : S.toGrp ⟶ C.G}

local notation "K" => SeparableClosure F

/-- Both split tori factor geometrically through the same commutative torus. Hence they
commute, and the first factors through the maximal second torus already over the base. -/
private theorem apartment_range_le (ha : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ p, s ≫ a.hom.hom = C.point p)
    (hb : IsMaximalSplitTorus b)
    (hsub' : ∀ s : GeometricLie.Points K S.toGrp, ∃ p, s ≫ b.hom.hom = C.point p) :
    (rationalPoints.map a).range ≤ (rationalPoints.map b).range := by
  have : IsAffineHom C.G.X.hom := C.redG.isAffineHom
  have hc : ∀ (U : Over (Spec (CommRingCat.of F))) (s : U ⟶ T.toGrp.X) (t : U ⟶ S.toGrp.X),
      Commute (s ≫ a.hom.hom) (t ≫ b.hom.hom) := by
    let := GaloisCocharacterDescent.faithful_algebraPullback F K
    let Q := Over.pullback (algebraBaseMap F K)
    intro U s t
    have hs : Q.map (s ≫ a.hom.hom) =
        (Q.map s ≫ (C.torusFactorHom ha hsub).hom.hom) ≫ C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun j => Q.map s ≫ j.hom.hom) (C.torusFactorHom_comp ha hsub).symm
    have ht : Q.map (t ≫ b.hom.hom) =
        (Q.map t ≫ (C.torusFactorHom hb hsub').hom.hom) ≫ C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun j => Q.map t ≫ j.hom.hom) (C.torusFactorHom_comp hb hsub').symm
    apply Q.map_injective
    rw [Functor.map_mul, Functor.map_mul, hs, ht]
    exact (commute_comp_hom C.torusIncl _ _).eq
  obtain ⟨j, hj⟩ := hb.exists_factor_of_commute ha.isSplitSubtorus.1 a hc
  rintro _ ⟨s, rfl⟩
  refine ⟨rationalPoints.map j s, ?_⟩
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, hj]

/-- Specialness supplies a normalizing representative in the reflection subgroup for
any Weyl action of the given torus, even if the witness to specialness uses another torus. -/
theorem exists_mem_reflectionGroup_of_special (hv : C.Special v) (ha : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ p, s ≫ a.hom.hom = C.point p)
    [Mono a.hom.hom.left] (n : normalizerPoints a) :
    ∃ m : normalizerPoints a, m.val ∈ C.reflectionGroup v ∧ weylAction a m = weylAction a n := by
  obtain ⟨S, hS, b, hb, hsub', hnorm⟩ := hv
  have hr : (rationalPoints.map a).range = (rationalPoints.map b).range :=
    le_antisymm (apartment_range_le ha hsub hb hsub') (apartment_range_le hb hsub' ha hsub)
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG T a ha.isSplitSubtorus
  have hn : n.val ∈ Subgroup.normalizer ((rationalPoints.map b).range : Set (rationalPoints C.G)) := by
    rw [← hr]
    exact (SetLike.ext_iff.mp hN _).mp n.2
  obtain ⟨g, hg, -, he⟩ := hnorm n hn
  have hz : n.val⁻¹ * g ∈ centralizerPoints a := by
    rw [hZ, Subgroup.mem_centralizer_iff]
    intro y hy
    have hy' : y ∈ (rationalPoints.map b).range := hr ▸ (show y ∈ (rationalPoints.map a).range from hy)
    obtain ⟨s, rfl⟩ := hy'
    calc
      _ = n.val⁻¹ * (n.val * rationalPoints.map b s * n.val⁻¹) * g := by group
      _ = n.val⁻¹ * g * rationalPoints.map b s := by rw [he s]; group
  let z : normalizerPoints a := ⟨_, centralizerPoints_le_normalizerPoints a hz⟩
  refine ⟨n * z, ?_, ?_⟩
  · change n.val * (n.val⁻¹ * g) ∈ C.reflectionGroup v
    rwa [mul_inv_cancel_left]
  · rw [map_mul, weylAction_eq_one_of_mem_centralizerPoints a (n := z) hz, mul_one]

omit [IsAffineHom T.X.hom] in
/-- The square of a lattice reflection is the identity. -/
theorem reflection_action_sq [IsAffineHom C.G.X.hom] [Mono a.hom.hom.left]
    (Dr : RelativeRootReflectionData a) (α : relativeRoots a) :
    weylAction a (Dr.representative α) ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro χ
  rw [sq, LinearEquiv.mul_apply, Dr.action, Dr.action, map_sub, LinearMap.sub_apply,
    map_zsmul, LinearMap.smul_apply, Dr.pair_self, smul_eq_mul]
  rw [show latticePairing T χ (Dr.coroot α) - latticePairing T χ (Dr.coroot α) * 2 =
    -latticePairing T χ (Dr.coroot α) by omega, neg_smul, sub_neg_eq_add, sub_add_cancel]
  rfl

end Langlands.Endoscopy.Weighted.Facet.Chart
