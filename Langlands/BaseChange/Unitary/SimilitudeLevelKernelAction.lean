import Langlands.BaseChange.Unitary.SimilitudeArchimedeanTensorTest
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof

/-! # The real scalar kernel on the level-fixed quotient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory IsDedekindDomain MeasureTheory NumberField
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints k G
local notation "A∞" => InfiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))

omit [LocallyOfFiniteType G.X.hom] in
private theorem infinite_rational_injective :
    Function.Injective (fun q : RationalGroupPoints k G => infinite k G (rational k G q)) := by
  let e := CommAlgCat.ofHom (Algebra.ofId k (InfiniteAdeleRing k))
  have he (q : RationalGroupPoints k G) : infinite k G (rational k G q) = G.affinePointMap e q := by
    change G.affinePointMap (CommAlgCat.ofHom (AlgHom.fst k (InfiniteAdeleRing k)
      (FiniteAdeleRing (𝓞 k) k))) (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k _)) q) = _
    rw [← MonoidHom.comp_apply, ← G.affinePointMap_comp, ← CommAlgCat.ofHom_comp,
      Algebra.comp_ofId]
  intro q q' h
  change infinite k G (rational k G q) = infinite k G (rational k G q') at h
  rw [he, he] at h
  apply G.affinePointEvaluation_injective (CommAlgCat.of k k)
  funext b
  apply (algebraMap k (InfiniteAdeleRing k)).injective
  have hv := congrArg (fun z => G.affinePointEvaluation (CommAlgCat.of k (InfiniteAdeleRing k)) z b) h
  simp only [G.affinePointEvaluation_map] at hv
  exact hv

omit [LocallyOfFiniteType G.X.hom] in
private theorem commute_rational_of_infinite (hG : IsConnectedReductive G)
    (q : RationalGroupPoints k G) (hq : ∀ x : A∞, Commute (infinite k G (rational k G q)) x)
    (g : A) : Commute (rational k G q) g := by
  have hq₀ : q ∈ Subgroup.center (RationalGroupPoints k G) := by
    apply Subgroup.mem_center_iff.mpr
    intro r
    apply (infinite_rational_injective (G := G))
    simpa only [map_mul] using (hq (infinite k G (rational k G r))).symm.eq
  have he (r : rationalPoints G) :
      rationalPointEquiv k G.X r = (ringTestSelfIso k).hom ≫ r := by
    apply RingPoint.ext
    simp only [rationalPointEquiv_left]
    change r.left = 𝟙 _ ≫ r.left
    simp
  let E : rationalPoints G ≃* RationalGroupPoints k G :=
    { toFun := fun r => (ringTestSelfIso k).hom ≫ r
      invFun := (rationalPointEquiv k G.X).symm
      left_inv := fun r => (congrArg (rationalPointEquiv k G.X).symm (he r).symm).trans
        ((rationalPointEquiv k G.X).symm_apply_apply r)
      right_inv := fun r => (he _).symm.trans ((rationalPointEquiv k G.X).apply_symm_apply r)
      map_mul' := fun r s => MonObj.comp_mul _ r s }
  let q' := E.symm q
  have hEq : E q' = q := E.apply_symm_apply q
  have hq' : q' ∈ Subgroup.center (rationalPoints G) := by
    apply Subgroup.mem_center_iff.mpr
    intro r
    apply E.injective
    simpa only [map_mul, hEq] using (Subgroup.mem_center_iff.mp hq₀ (E r))
  have hq₁ : q' ∈ schemeCenterPoints G :=
    (infiniteFieldCenterComparison k G hG).symm ▸ hq'
  let f : ringTest k (AdeleRing (𝓞 k) k) ⟶ ringTest k k :=
    (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (Algebra.ofId k (AdeleRing (𝓞 k) k))).op
  have h : Commute ((f ≫ (ringTestSelfIso k).hom) ≫ q') g :=
    hq₁ _ (f ≫ (ringTestSelfIso k).hom) g
  change Commute (f ≫ q) g
  have heq : (ringTestSelfIso k).hom ≫ q' = (q : ringTest k k ⟶ G.X) := hEq
  simpa only [Category.assoc, heq] using h

variable {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {I : Type} [Fintype I] {n : ℕ} {S : Finset (Langlands.Global.FinitePlace k)}

local notation "Γ" => positiveRationalSubgroup k G T i
local notation "vQ" => positiveRationalQuotientHaarMeasure k G T i
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))

/-- Every archimedean scalar in the torus kernel can be completed in the
finite level to a central positive-principal element. -/
theorem SimilitudeArchimedeanChart.exists_central_kernelPair
    (hG : IsConnectedReductive G) (d : SimilitudeTraceNormalization k G i)
    {U : SimilitudeTensorLevel k G S} (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n)
    (ha : a.AtLevel U) (x : SimilitudeArchScalars I) (hx : a.torus x = 1) :
    ∃ b ∈ U.finiteOpenSubgroup,
      pair k G (a.coordinates.symm (x, 1)) b ∈ Γ ∧
      pair k G (a.coordinates.symm (x, 1)) b ∈ Subgroup.center A := by
  let := d.finiteIndex
  obtain ⟨b, hb, hΓ⟩ := ha.2 x hx
  let y := a.coordinates.symm (x, 1)
  obtain ⟨r, q, hq⟩ := (mem_positiveRationalSubgroup_iff k G T i
    d.injective PUnit e d.central (pair k G y b)).mp hΓ
  let rA := positivePointMap k G T i r
  have hy (z : A∞) : Commute y z := by
    change y * z = z * y
    apply a.coordinates.injective
    simp only [map_mul, y, ContinuousMulEquiv.apply_symm_apply]
    exact Prod.ext (mul_comm _ _) (by simp)
  have hr (z : A) : Commute rA z := positivePointMap_commute k G T i d.central r z
  have hqInf (z : A∞) : Commute (infinite k G (rational k G q)) z := by
    have h := congrArg (infinite k G) hq
    simp only [map_mul, infinite_pair] at h
    have hrInf : Commute (infinite k G rA) z := by
      have h := (hr (ofInfinite k G z)).map (infinite k G).toMonoidHom
      change Commute (infinite k G rA) (infinite k G (ofInfinite k G z)) at h
      simpa only [infinite_ofInfinite] using h
    have hc := hrInf.inv_left.mul_left (hy z)
    rw [← h, inv_mul_cancel_left] at hc
    exact hc
  refine ⟨b, (U.mem_finiteOpenSubgroup b).mpr hb, hΓ, ?_⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  rw [← hq]
  exact ((hr z).mul_left (commute_rational_of_infinite hG q hqInf z)).symm.eq

/-- A central positive-principal element acts as the identity on the quotient. -/
theorem similitudeQuotientRightAction_eq_self_of_central
    (d : SimilitudeTraceNormalization k G i)
    (x : A) (hx : x ∈ Γ) (hc : x ∈ Subgroup.center A) (v : Lp ℂ 2 vQ) :
    letI := d.finiteIndex
    letI := d.rightInvariant
    haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central x v = v := by
  let := d.finiteIndex
  let := d.rightInvariant
  have h (q : PositiveRationalQuotient k G T i) : LeftCosetSpace.rightTranslate Γ x q = q := by
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    rw [LeftCosetSpace.rightTranslate_mk, (Subgroup.mem_center_iff.mp hc y)]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨x, hx⟩ y
  rw [haarQuotientL2BoundedRightAction_apply]
  apply Lp.ext
  filter_upwards [coeFn_quotientL2RightTranslate k G T i vQ
    (haarQuotientMeasureRightInvariant k G T i d.injective PUnit e d.central) x v]
  intro q hq
  exact hq.trans (congrArg (fun w => v w) (h q))

end Langlands.BaseChange.Unitary
