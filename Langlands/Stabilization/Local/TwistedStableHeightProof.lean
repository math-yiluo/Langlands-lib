import Langlands.Stabilization.Local.TwistedStableHeight

/-! # The height and support of regular stable sums -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme GroupScheme.GaloisPointComparison
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

private theorem point_comp {J K : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ J) (g : J ⟶ K) (x : rationalPoints G) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x :=
  Category.assoc x f.hom.hom g.hom.hom

set_option maxHeartbeats 1000000 in
private theorem char_eq {p q : rationalPoints G} (h : geometricConjugate α p q)
    (χ : FixedCharacter α) : rationalCharacterEval χ.val p = rationalCharacterEval χ.val q := by
  let L := AlgebraicClosure F
  let M := (Gm (Spec (CommRingCat.of F))).toGrp
  let B := GroupScheme.baseChange (baseMap F L)
  let u := χ.val.toMul
  have hu : α.hom ≫ u = u := congrArg Additive.toMul χ.property
  have hb : B.map α.hom ≫ B.map u = B.map u := by rw [← B.map_comp, hu]
  obtain ⟨x, hx⟩ := (StableRepresentatives.geometricConjugate_iff α p q).mp h
  change x⁻¹ * rationalExtend F L G p * rationalPoints.map (B.map α.hom) x =
    rationalExtend F L G q at hx
  have he : rationalPoints.map u p = rationalPoints.map u q := by
    apply (rationalCoeffEquiv F M).injective
    apply GaloisPoint.extend_injective F L M
    rw [← baseChangeCoeffEquiv_rationalExtend, ← baseChangeCoeffEquiv_rationalExtend]
    apply congrArg (baseChangeCoeffEquiv F L M)
    rw [GaloisPointComparison.rationalExtend_map, GaloisPointComparison.rationalExtend_map, ← hx]
    change rationalPoints.map (B.map u) _ = rationalPoints.map (B.map u) _
    rw [map_mul, map_mul, map_inv, point_comp, hb]
    let e := (baseChangeCoeffEquiv F L M).trans
      (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F L))
    apply e.injective
    rw [map_mul, map_mul, map_inv, mul_comm _ (e (rationalPoints.map (B.map u) x)),
      mul_inv_cancel_left]
  exact congrArg (Gm.affinePointsEquiv (𝟙 _)) he

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem geometric_height [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {p q : rationalPoints G} (h : geometricConjugate α p q) :
    (twistedHeight α).height p = (twistedHeight α).height q := by
  apply congrArg ((twistedHeight α).origin + ·)
  apply Subtype.ext
  funext χ
  change (localHeight G p).toAdd χ.val = (localHeight G q).toAdd χ.val
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, char_eq h χ]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem orbit_geometric (α : G ≅ G) (x p : rationalPoints G) :
    geometricConjugate α p ((rationalTwist α).conj x p) := by
  refine (StableRepresentatives.geometricConjugate_iff α _ _).mpr
    ⟨rationalExtend F (AlgebraicClosure F) G x, ?_⟩
  change _ = rationalExtend F (AlgebraicClosure F) G (x⁻¹ * p * rationalPoints.map α.hom x)
  rw [map_mul, map_mul, map_inv, GaloisPointComparison.rationalExtend_map]
  rfl

set_option maxHeartbeats 1300000 in
theorem twistedStableHeight : TwistedStableHeightStatement := by
  intro F _ _ _ _ _ Y
  refine ⟨fun _ _ h => geometric_height h, ?_, ?_⟩
  · intro p
    let r := (Y.S.representatives p).reps
    let O := {y | ∃ q ∈ r, ∃ x, (rationalTwist Y.θ).conj x (Y.E.project q.val) = y}
    have hf : FiniteOrbits (rationalTwist Y.θ) O := by
      refine ⟨(fun q : SimultaneousTransfer.Regular Y.φ => Y.E.project q.val) '' (r : Set _),
        r.finite_toSet.image (fun q => Y.E.project q.val), ?_⟩
      rintro y ⟨q, hq, x, hx⟩
      exact ⟨_, ⟨q, hq, rfl⟩, x, Subgroup.mem_top _, hx⟩
    have ho : Y.tests.eval p ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype
        Y.E.project O := by
      intro f h
      change (∑ q ∈ r, Y.S.normalized Y.s q) f = 0
      erw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hz : Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) f = 0 := by
        funext v
        induction v using Quotient.inductionOn with
        | h x =>
          exact h (Y.S.action.act x q.val) ⟨q, hq, x, (Y.S.action.projects x q.val).symm⟩
      erw [Stable.normalized, LinearMap.smul_apply]
      simp [integrateForms, hz]
    refine ⟨⟨O, hf, ho⟩, onSet_mono _ _ ?_ ho⟩
    rintro _ ⟨q, hq, x, rfl⟩
    exact ((geometric_height (Y.E.geometric_project ((Y.S.representatives p).stable q hq))).trans
      (geometric_height (orbit_geometric Y.θ x (Y.E.project q.val)))).symm
  · intro Ω hΩ
    let D := twistedHeight Y.θ
    have hl : IsLocallyConstant D.height := D.loc.comp (D.origin + ·)
    have hf : (D.height '' Ω).Finite := by
      let _ : TopologicalSpace (HeightImage Y.θ) := ⊥
      have : DiscreteTopology (HeightImage Y.θ) := ⟨rfl⟩
      exact (hΩ.image hl.continuous).finite_of_discrete
    refine ⟨hf.toFinset, fun p hp => Set.disjoint_left.mpr ?_⟩
    rintro y hy ⟨x, z, hz, he⟩
    apply hp
    refine hf.mem_toFinset.mpr ⟨z, hz, ?_⟩
    change y = (rationalTwist Y.θ).conj (MulOpposite.unop x) z at he
    subst y
    exact (geometric_height (orbit_geometric Y.θ (MulOpposite.unop x) z)).trans hy

end Langlands.Stabilization.Local.Twisted
