import Langlands.Endoscopy.GeometricTransfer.ArchRowCovariance

/-! # Central covariance and choice of stable representatives in the archimedean quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

private theorem conj_mul_center (c : rationalPoints E.C.toGrp) (x p : rationalPoints J) :
    (rationalTwist φ).conj x (E.includeCenter c * p) =
      E.includeCenter c * (rationalTwist φ).conj x p := by
  change x⁻¹ * (E.includeCenter c * p) * rationalPoints.map φ.hom x =
    E.includeCenter c * (x⁻¹ * p * rationalPoints.map φ.hom x)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (E.central.map_mem_center c)]
  simp only [mul_assoc]

variable [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)]

/-- Change variables on full-centralizer quotients upstairs. -/
theorem auxiliary_translate (hs : S.Coherent) (p q : Regular φ) (c : rationalPoints E.C.toGrp)
    (x : rationalPoints J) (hx : E.includeCenter c * (rationalTwist φ).conj x p.val = q.val)
    (g : auxiliaryTests S W) :
    orbital (rationalTwist φ) q.val le_rfl (S.orbit q) 1 g.val = ((S.χ c)⁻¹ : ℂˣ).val *
      orbital (rationalTwist φ) p.val le_rfl (S.orbit p) 1 g.val := by
  let : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
  obtain ⟨e, he, hm⟩ := hs p q c x hx
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (S.orbit q).closed x⁻¹ e
    (by simpa only [inv_inv] using he) S.dg (S.orbit p).dh (S.orbit q).dh hm
    (S.orbit p).ν (S.orbit p).compat
  let r (t : Regular φ) := weightedOrbit (rationalTwist φ) t.val le_rfl 1 g.val
  have hr (z : LeftQuotient ((rationalTwist φ).centralizer p.val)) :
      r q (u z) = ((S.χ c)⁻¹ : ℂˣ).val * r p z := by
    have hker (t : Regular φ) : (rationalTwist φ).centralizer t.val ≤
        (1 : rationalPoints J →* ℂˣ).ker := fun _ _ => rfl
    induction z using Quotient.inductionOn with
    | h y =>
      rw [hu]
      simp only [r, weightedOrbit, dite_eq_left (hker p), dite_eq_left (hker q),
        descend_mk, MonoidHom.one_apply, Units.val_one, one_mul]
      rw [← hx, conj_mul_center, ← TwistedSpace.conj_mul, mul_inv_cancel_left, g.property.2.1]
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (S.orbit q).compat) (r q)).symm.trans ?_
  change (∫ z, r q (u z) ∂(S.orbit p).ν) = _
  simp_rw [hr]
  exact integral_const_mul _ _

theorem raw_stable_translate (hs : S.Coherent) (δ ε : Regular φ)
    (T : StableRepresentatives φ δ) (U : StableRepresentatives φ ε)
    (c : rationalPoints E.C.toGrp) (hc : geometricConjugate φ (E.includeCenter c * δ.val) ε.val)
    (g : auxiliaryTests S W) :
    stableOrbitalIntegral S ε U g = ((S.χ c)⁻¹ : ℂˣ).val * stableOrbitalIntegral S δ T g := by
  rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
  exact T.sum_translate U E c hc _ _ fun q p x hx => auxiliary_translate S W hs p q c x hx g

variable [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom] (k : StableConverges S W)

theorem individual_translate (hs : S.Coherent) (p q : Regular φ) (c : rationalPoints E.C.toGrp)
    (x : rationalPoints J) (hx : E.includeCenter c * (rationalTwist φ).conj x p.val = q.val)
    (g : (aux S W).tests) :
    individual S W k q g = ((S.χ c)⁻¹ : ℂˣ).val * individual S W k p g := by
  have hk : E.project (E.includeCenter c) = 1 := by
    rw [← MonoidHom.mem_ker, E.project_ker]
    exact ⟨c, rfl⟩
  have hd : movingDet (adjointDifferential θ (E.project q.val)) =
      movingDet (adjointDifferential θ (E.project p.val)) := by
    rw [← hx, map_mul, hk, one_mul, E.project_conj, moving_conj]
  change (Real.sqrt (absF (movingDet (adjointDifferential θ (E.project q.val)))) : ℂ) *
    orbital (rationalTwist φ) q.val le_rfl (S.orbit q) 1 (toAux S W g).val = _
  rw [hd, auxiliary_translate S W hs p q c x hx, mul_left_comm]
  rfl

/-- The projected discriminant normalization has the same central character as the raw sum. -/
theorem stable_translate (hs : S.Coherent) (δ ε : Regular φ)
    (T U : ∀ t : Regular φ, StableRepresentatives φ t)
    (c : rationalPoints E.C.toGrp) (hc : geometricConjugate φ (E.includeCenter c * δ.val) ε.val)
    (g : (aux S W).tests) :
    stable S W k U ε g = ((S.χ c)⁻¹ : ℂˣ).val * stable S W k T δ g := by
  rw [stable, stable, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  exact (T δ).sum_translate (U ε) E c hc _ _ fun q p x hx => individual_translate S W k hs p q c x hx g

theorem stable_independent (hs : S.Coherent) (T U : ∀ t : Regular φ, StableRepresentatives φ t) :
    stable S W k U = stable S W k T := by
  funext δ
  apply LinearMap.ext
  intro g
  simpa using stable_translate S W k hs δ δ T U 1 (self_translate E δ) g

variable [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]

theorem stableSpace_independent (hs : S.Coherent)
    (T U : ∀ t : Regular φ, StableRepresentatives φ t) : stableSpace S W k U = stableSpace S W k T := by
  unfold stableSpace
  rw [stable_independent S W k hs T U]

variable (hs : S.Coherent) (T U : ∀ t : Regular φ, StableRepresentatives φ t)

private def changeMap (h : S.Coherent) : SI S W k T →L[ℂ] SI S W k U :=
  (stableSpace S W k T).tests.kernel.liftQL (stableSpace S W k U).proj (by
    intro f hf
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (Submodule.mem_iInf _).mpr
    intro p
    change Regular φ at p
    change (aux S W).tests at f
    change stable S W k U p f = 0
    rw [stable_independent S W k h T U]
    exact (Submodule.mem_iInf _).mp hf p)

/-- The identity on auxiliary tests identifies the two topological stable quotients. -/
def changeRepresentatives (h : S.Coherent) : SI S W k T ≃L[ℂ] SI S W k U where
  __ := changeMap S W k T U h
  invFun := changeMap S W k U T h
  left_inv x := by
    obtain ⟨f, rfl⟩ := (stableSpace S W k T).proj_surjective x
    rfl
  right_inv x := by
    obtain ⟨f, rfl⟩ := (stableSpace S W k U).proj_surjective x
    rfl
  continuous_invFun := (changeMap S W k U T h).continuous

theorem changeRepresentatives_proj (g : (aux S W).tests) :
    changeRepresentatives S W k T U hs ((stableSpace S W k T).proj g) =
      (stableSpace S W k U).proj g := rfl

theorem changeRepresentatives_eval (x : SI S W k T) (δ : Regular φ) :
    (stableSpace S W k U).tests.eval δ (changeRepresentatives S W k T U hs x) =
      (stableSpace S W k T).tests.eval δ x := by
  obtain ⟨g, rfl⟩ := (stableSpace S W k T).proj_surjective x
  change (aux S W).tests at g
  change stable S W k U δ g = stable S W k T δ g
  rw [stable_independent S W k hs T U]

set_option maxHeartbeats 800000 in
theorem changeRepresentatives_stabilize (x : (upstairs S W k).Q) :
    changeRepresentatives S W k T U hs (stabilize S W k T x) = stabilize S W k U x := by
  obtain ⟨g, rfl⟩ := (upstairs S W k).proj_surjective x
  exact changeRepresentatives_proj S W k hs T U g

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
