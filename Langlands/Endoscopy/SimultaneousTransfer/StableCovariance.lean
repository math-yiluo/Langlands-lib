import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.Analysis.Local.QuotientConjugateProof
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # Central translation of stable auxiliary orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- An intertwiner identifies the quotients by the fixed subspaces and
conjugates the two induced displacement maps. -/
theorem movingDet_congr {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a b : Module.End F V) (e : V ≃ₗ[F] V)
    (he : ∀ v, e (a v) = b (e v)) : movingDet a = movingDet b := by
  let f := LinearMap.id - a
  let g := LinearMap.id - b
  let P := LinearMap.ker f
  let Q := LinearMap.ker g
  have h (v : V) : e (f v) = g (e v) := by
    change e (v - a v) = e v - b (e v)
    rw [map_sub, he]
  have hm : P.map e.toLinearMap = Q := by
    ext v
    obtain ⟨x, rfl⟩ := e.surjective v
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [← e.injective hyx]
      exact LinearMap.mem_ker.mpr ((h y).symm.trans (by rw [LinearMap.mem_ker.mp hy, map_zero]))
    · intro hx
      refine ⟨x, LinearMap.mem_ker.mpr (e.injective ?_), rfl⟩
      rw [h, LinearMap.mem_ker.mp hx, map_zero]
  let E := Submodule.Quotient.equiv P Q e hm
  unfold movingDet
  dsimp only
  rw [← LinearMap.det_conj _ E]
  congr 1
  apply LinearMap.ext
  intro w
  obtain ⟨y, rfl⟩ := E.surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨v, rfl⟩ := P.mkQ_surjective y
  exact congrArg Q.mkQ (h v)

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J}

/-- Conjugation by `x` intertwines the twisted adjoints at `p^x` and `p`. -/
theorem adjointAt_conj (θ : H ≅ H) (x p : rationalPoints H) :
    (adjointAt θ ((rationalTwist θ).conj x p)).hom ≫ (H.innerIso x).hom =
      (H.innerIso x).hom ≫ (adjointAt θ p).hom := by
  change (adjointAt θ (x⁻¹ * p * (x ≫ θ.hom.hom.hom))).hom ≫ _ = _
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    ← innerIso_mul_hom, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    innerIso_mul_hom, ← Category.assoc, ← innerIso_hom_comp, Category.assoc]

/-- The discriminant is constant on rational twisted conjugacy classes. -/
theorem sqrtDiscriminant_conj [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (θ : H ≅ H) (x p : rationalPoints H) :
    sqrtDiscriminant θ ((rationalTwist θ).conj x p) = sqrtDiscriminant θ p := by
  have hd := movingDet_congr (adjointDifferential θ ((rationalTwist θ).conj x p))
    (adjointDifferential θ p) (Lie.targetEquiv (H.innerIso x) F) (by
      intro v
      apply Additive.toMul.injective
      apply Subtype.ext
      simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
        Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj])
  unfold sqrtDiscriminant sqrtMovingDet
  rw [hd]

private theorem reverse_conj {G X : Type*} [Group G] {B : TwistedSpace G X}
    {x : G} {p q : X} (h : B.conj x p = q) : B.conj x⁻¹ q = p := by
  rw [← h, ← B.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, B.one_left, B.right_one]

private theorem conj_central_mul {z : rationalPoints J}
    (hz : z ∈ Subgroup.center (rationalPoints J)) (x p : rationalPoints J) :
    (rationalTwist φ).conj x (z * p) = z * (rationalTwist φ).conj x p := by
  change x⁻¹ * (z * p) * rationalPoints.map φ.hom x = z * (x⁻¹ * p * rationalPoints.map φ.hom x)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp hz]
  simp only [mul_assoc]

namespace geometricConjugate

variable {p q r : rationalPoints J}

theorem symm (h : geometricConjugate φ p q) : geometricConjugate φ q p := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x⁻¹, reverse_conj hx⟩

theorem trans (h : geometricConjugate φ p q) (k : geometricConjugate φ q r) :
    geometricConjugate φ p r := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨x * y, by rw [TwistedSpace.conj_mul, hx, hy]⟩

/-- The image of the torus stays central after passage to the algebraic closure. -/
theorem translate (h : geometricConjugate φ p q) (E : Auxiliary θ φ)
    (c : rationalPoints E.C.toGrp) :
    geometricConjugate φ (E.includeCenter c * p) (E.includeCenter c * q) := by
  let b := toAlgebraicClosure F
  let e := baseChangeBasePointsEquiv b J
  let z := E.includeCenter c
  have hz : baseChangeBasePoint b J z ∈
      Subgroup.center (rationalPoints ((GroupScheme.baseChange b).obj J)) := by
    have hc : J.constantPoint z (Over.mk b) ∈ (center J).carrier (Over.mk b) :=
      (center J).comp_mem _ (E.central _ c)
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply e.injective
    rw [map_mul, map_mul]
    change e x * e (e.symm _) = e (e.symm _) * e x
    rw [e.apply_symm_apply]
    exact (commute_of_mem_center hc (e x)).eq.symm
  have hm (v : rationalPoints J) : baseChangeBasePoint b J (z * v) =
      baseChangeBasePoint b J z * baseChangeBasePoint b J v := by
    rw [baseChangeBasePoint, constantPoint_mul, map_mul]
    rfl
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  rw [hm, hm, conj_central_mul hz, hx]

end geometricConjugate

/-- Transfer a sum between two arbitrary transversals using a comparison on
pairs of representatives related by translation and rational conjugacy. -/
theorem StableRepresentatives.sum_translate {M : Type*} [AddCommMonoid M]
    {p q : Regular φ} (R : StableRepresentatives φ p) (T : StableRepresentatives φ q)
    (E : Auxiliary θ φ) (c : rationalPoints E.C.toGrp)
    (hpq : geometricConjugate φ (E.includeCenter c * p.val) q.val)
    (f g : Regular φ → M) (hfg : ∀ t r : Regular φ, ∀ x : rationalPoints J,
      E.includeCenter c * (rationalTwist φ).conj x r.val = t.val → f t = g r) :
    ∑ t ∈ T.reps, f t = ∑ r ∈ R.reps, g r := by
  have matchRep (t : Regular φ) (ht : t ∈ T.reps) :
      ∃ r ∈ R.reps, ∃ x : rationalPoints J,
        E.includeCenter c * (rationalTwist φ).conj x r.val = t.val := by
    have hu := (hpq.trans (T.stable t ht)).translate E c⁻¹
    rw [map_inv, inv_mul_cancel_left] at hu
    obtain ⟨r, hr, x, hx⟩ := R.covers _ hu
    exact ⟨r, hr, x, by rw [hx, mul_inv_cancel_left]⟩
  choose r hr x hx using matchRep
  have hc := E.central.map_mem_center c
  refine Finset.sum_bij r hr ?_ ?_ (fun t ht => hfg _ _ _ (hx t ht))
  · intro t ht u hu he
    apply T.unique t ht u hu ((x t ht)⁻¹ * x u hu)
    have htx := hx t ht
    rw [← conj_central_mul hc] at htx
    rw [TwistedSpace.conj_mul, reverse_conj htx, he, conj_central_mul hc]
    exact hx u hu
  · intro a ha
    have hu := hpq.symm.trans ((R.stable a ha).translate E c)
    obtain ⟨t, ht, y, hy⟩ := T.covers _ hu
    refine ⟨t, ht, R.unique _ (hr t ht) a ha (x t ht * y) ?_⟩
    apply mul_left_cancel (a := E.includeCenter c)
    rw [TwistedSpace.conj_mul, ← conj_central_mul hc, hx, hy]

variable [TopologicalSpace F] [IsAffine H.X.left] [IsAffine J.X.left] {E : Auxiliary θ φ}

/-- Twisted conjugation through a lift commutes with central translation. -/
theorem Auxiliary.Action.act_translate (A : E.Action) (c : rationalPoints E.C.toGrp)
    (x : rationalPoints H) (p : rationalPoints J) :
    A.act x (E.includeCenter c * p) = E.includeCenter c * A.act x p := by
  obtain ⟨y, rfl⟩ := A.surjective x
  rw [A.lifted, A.lifted, conj_central_mul (E.central.map_mem_center c)]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType H.X.hom]

/-- Covariance of a single normalized form for a pair of related lifts. -/
theorem Stable.normalized_translate [IsAffineHom H.X.hom] (S : Stable E)
    (coh : S.Coherent) (h : S.Converges) (p q : Regular φ)
    (c : rationalPoints E.C.toGrp) (x : rationalPoints H)
    (hx : E.includeCenter c * S.action.act x p.val = q.val) :
    S.normalized h q = ((S.χ c)⁻¹ : ℂˣ).val • S.normalized h p := by
  have hk : E.project (E.includeCenter c) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [S.action.kernel]
    exact ⟨c, rfl⟩
  have hd : sqrtDiscriminant θ (E.project q.val) = sqrtDiscriminant θ (E.project p.val) := by
    rw [← hx, map_mul, hk, one_mul, S.action.projects, sqrtDiscriminant_conj]
  obtain ⟨e, he, hm⟩ := coh p q c x hx
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (S.measures q).closed x⁻¹ e
    (by simpa only [inv_inv] using he) S.dg (S.measures p).dh (S.measures q).dh hm
    (S.measures p).ν (S.measures p).compat
  apply LinearMap.ext
  intro f
  let R := fun t => E.restriction S.χ S.action t (S.projection t) f
  have hR (z : LeftQuotient (neutralPoints (S.projection p).i)) :
      R q (u z) = ((S.χ c)⁻¹ : ℂˣ).val * R p z := by
    induction z using Quotient.inductionOn with
    | h y =>
      rw [hu]
      change f.val (S.action.act (x⁻¹ * y) q.val) = _ * f.val (S.action.act y p.val)
      rw [← hx, S.action.act_translate, ← S.action.mul, mul_inv_cancel_left,
        f.property.2.1]
  have hi : (∫ z, R q z ∂(S.measures q).ν) =
      ((S.χ c)⁻¹ : ℂˣ).val * ∫ z, R p z ∂(S.measures p).ν := by
    refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
      (hp _ (S.measures q).compat) (R q)).symm.trans ?_
    change (∫ z, R q (u z) ∂(S.measures p).ν) = _
    simp_rw [hR]
    exact integral_const_mul _ _
  change sqrtDiscriminant θ (E.project q.val) * (∫ z, R q z ∂(S.measures q).ν) =
    ((S.χ c)⁻¹ : ℂˣ).val * (sqrtDiscriminant θ (E.project p.val) *
      ∫ z, R p z ∂(S.measures p).ν)
  rw [hd, hi, mul_left_comm]

/-- Stable auxiliary forms transform by the inverse character on translated
geometric classes, independently of the chosen rational representatives. -/
theorem stableCovariance : StableCovarianceStatement.{u} := by
  intro F _ _ _ _ _ H J _ _ _ _ _ θ φ E S coh h p q c hpq R T
  rw [Finset.smul_sum]
  refine R.sum_translate T E c hpq _ _ ?_
  intro t r x hx
  apply S.normalized_translate coh h r t c (E.project x)
  rw [S.action.lifted, hx]

end Langlands.Endoscopy.SimultaneousTransfer
