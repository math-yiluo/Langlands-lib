import Langlands.GroupScheme.Torus.WeylGroupSchemeFiniteEtaleProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent
import Langlands.GroupScheme.Torus.WeylGroupSchemeBaseChange
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.IntegralParabolicCovering

/-! # Integral factors of rational normalizer points -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.GroupScheme.IntegralParabolicCovering

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
  [Finite (IsLocalRing.ResidueField R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of R))} {T : CommGroupScheme (Spec (CommRingCat.of R))}
  (t : T.toGrp ⟶ G)

/-- Factor a normalizer point into a torus point and an integral point, by extending
its class in the finite étale Weyl quotient and lifting through the torus torsor. -/
theorem exists_torus_integral_factor (hG : IsReductive G) (hT : RelativeTorus.IsTorus T.toGrp)
    (ht : IsClosedSubgroup t) (hm : IsFibrewiseMaximalTorus t)
    (g : rationalPoints ((GroupScheme.baseChange (Spec.algebraMap R K)).obj G))
    (hg : g ∈ normalizerPoints (T := (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap R K)).map t)) :
    ∃ (h : Over.mk (Spec.algebraMap R K) ⟶ T.X) (x : RationalPoint R G.X),
      (h ≫ t.hom.hom) * ((Over.homMk (Spec.algebraMap R K) (by simp) :
        Over.mk (Spec.algebraMap R K) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R)))) ≫ x) =
          baseChangeBasePointsEquiv (Spec.algebraMap R K) G g := by
  obtain ⟨N, n, _, _, W, q, hncl, hn, _, _, hfin, _, hflat, hsurj, _, hker⟩ :=
    weylGroupSchemeFiniteEtale _ G hG T t hT ht hm
  have hC := relativeTorusCentralizer_eq_range_of_fibrewiseMaximal hG hT t ht hm
  have hle : SubgroupFunctor.range t ≤ torusNormalizer t :=
    hC.ge.trans (torusCentralizer_le_torusNormalizer t)
  let i := hn.factorHom t hle
  have hi : i ≫ n = t := hn.factorHom_comp t hle
  have hit : i.hom.hom ≫ n.hom.hom = t.hom.hom := congrArg (fun a => a.hom.hom) hi
  have : IsClosedImmersion t.hom.hom.left := ht
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have : Mono i.hom.hom := mono_of_mono_fac hit
  have : Mono n.hom.hom := hn.1
  have hfib (U : Over (Spec (CommRingCat.of R))) (a b : U ⟶ N.X) :
      a ≫ q.hom.hom = b ≫ q.hom.hom ↔ a⁻¹ * b ∈ (SubgroupFunctor.range i).carrier U := by
    rw [← inv_mul_eq_one, ← GrpObj.inv_comp, ← MonObj.mul_comp, hker, hC]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h
      exact SubgroupFunctor.mem_range.mpr ⟨y, (cancel_mono n.hom.hom).mp (by
        rw [Category.assoc, hit, hy])⟩
    · intro h
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h
      exact SubgroupFunctor.mem_range.mpr ⟨y, by rw [← hy, Category.assoc, hit]⟩
  have : QuasiCompact q.hom.hom.left := by
    have : IsAffineHom G.X.hom := hG.isAffineHom
    have : IsAffineHom N.X.hom := hncl.isAffineHom
    have : QuasiCompact (q.hom.hom.left ≫ W.X.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp _ W.X.hom
  have : Smooth T.X.hom := hT.smooth
  have : IsAffineHom T.X.hom := hT.isAffineHom
  have : Finite (R ⧸ IsLocalRing.maximalIdeal R) :=
    (inferInstance : Finite (IsLocalRing.ResidueField R))
  have hc : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap R
      (R ⧸ IsLocalRing.maximalIdeal R))).obj T.toGrp).X.left :=
    (hT.baseChange (Spec.algebraMap R (IsLocalRing.ResidueField R))).isTorus.connectedSpace
  let s := Spec.algebraMap R K
  have : Mono ((GroupScheme.baseChange s).map t).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := MorphismProperty.monomorphisms _) s
      t.hom.hom inferInstance
  have hng := torusNormalizer_isRepresentedBy_baseChange s t hn
  have hmem := normalizerPoints_le_torusNormalizer (T := (CommGroupScheme.baseChange s).obj T)
    ((GroupScheme.baseChange s).map t) hg
  rw [← hng.2] at hmem
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hmem
  obtain ⟨h, x, hx⟩ := exists_mul_rationalPoint R (IsLocalRing.maximalIdeal R) K N T.toGrp
    q.hom.hom i hfib hc (baseChangeBasePointsEquiv s N y)
  refine ⟨h, x ≫ n.hom.hom, ?_⟩
  rw [← hy, baseChangeBasePointsEquiv_comp, ← hx, MonObj.mul_comp, Category.assoc, hit,
    Category.assoc]

end Langlands.GroupScheme.IntegralParabolicCovering
