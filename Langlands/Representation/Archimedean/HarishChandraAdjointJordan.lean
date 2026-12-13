import Langlands.Algebra.LieAutomorphismJordan
import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Algebra.UnipotentLieAutomorphismLog
import Langlands.Geometry.Manifold.AdjointOneParameterExponential
import Langlands.Geometry.Manifold.BoundarylessExponential
import Langlands.Representation.Archimedean.HarishChandraUnimodular
import Mathlib.Algebra.Lie.Derivation.Killing

/-! # The multiplicative adjoint Jordan decomposition in a real group -/

noncomputable section

open LieAlgebra Module
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Geometry.Manifold Langlands.LinearAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Reductive

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ (L ⧸ center ℝ L)]

local notation "S" => derivedSeries ℝ L 1
local notation "Z" => center ℝ L

private theorem exists_derived_ad_eq_of_annihilates_center (D : LieDerivation ℝ L L)
    (hD : ∀ x ∈ Z, D x = 0) : ∃ X : S, ad ℝ L (X : L) = D.toLinearMap := by
  have hl (x y : L) : ⁅x, y⁆ ∈ S := by
    change ⁅x, y⁆ ∈ ((S : LieSubalgebra ℝ L).toSubmodule)
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  have hP : (S).toSubmodule ≤ (S).toSubmodule.comap D.toLinearMap := by
    have h : Submodule.span ℝ {⁅x, y⁆ | (x : L) (y : L)} ≤
        (S).toSubmodule.comap D.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      change D ⁅x, y⁆ ∈ S
      rw [D.apply_lie_eq_add]
      exact (S).add_mem (hl x (D y)) (hl (D x) y)
    rwa [← coe_derivedSeries_one_eq] at h
  let D₀ : LieDerivation ℝ S S :=
    ⟨D.toLinearMap.restrict (fun _ hx => hP hx), fun x y => Subtype.ext (D.leibniz' x y)⟩
  let : IsKilling ℝ S := (derivedCenterQuotientEquiv (K := ℝ) (L := L)).symm.isKilling
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad D₀
  refine ⟨X, LinearMap.ext fun y => ?_⟩
  let e := centerProdDerivedEquiv (K := ℝ) (L := L)
  obtain ⟨⟨z, s⟩, rfl⟩ := e.surjective y
  have he : e (z, s) = (z : L) + (s : L) := centerProdDerivedEquiv_apply z s
  change (ad ℝ L (X : L)) (e (z, s)) = D.toLinearMap (e (z, s))
  rw [he, map_add, map_add]
  have hz : (ad ℝ L (X : L)) (z : L) = 0 := z.2 (X : L)
  have hDz : D.toLinearMap (z : L) = 0 := hD z z.2
  have hs : (ad ℝ L (X : L)) (s : L) = D.toLinearMap (s : L) := by
    have h := congrArg (fun A : LieDerivation ℝ S S => (A s : L)) hX
    change (↑((LieDerivation.ad ℝ S X) s) : L) = ↑(D₀ s) at h
    rw [LieDerivation.ad_apply_apply] at h
    exact h
  simpa only [hz, hDz, zero_add] using hs

private theorem lieEquiv_apply_eq_self_of_commute_ad (e : L ≃ₗ⁅ℝ⁆ L) (X : S)
    (h : Commute e.toLinearEquiv.toLinearMap (ad ℝ L (X : L))) :
    e (X : L) = X := by
  have hZ : e (X : L) - X ∈ Z := by
    apply (LieModule.mem_maxTrivSubmodule ℝ L L _).mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    have hc : e ⁅(X : L), z⁆ = ⁅(X : L), e z⁆ := LinearMap.congr_fun h.eq z
    change ⁅e z, e (X : L) - (X : L)⁆ = 0
    rw [← lie_skew, sub_lie, ← e.map_lie, hc, sub_self, neg_zero]
  have hS : e (X : L) - X ∈ S := (S).sub_mem
    (LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
      (LieIdeal.mem_map (f := e.toLieHom) X.2)) X.2
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := ℝ) (L := L)).disjoint) _ hZ hS)

omit [IsKilling ℝ (L ⧸ center ℝ L)] in
private theorem unipotentLieAutomorphism_apply_eq_self_of_fixes_center (e : L ≃ₗ⁅ℝ⁆ L)
    (h : ∀ x ∈ Z, e x = x) (x : L) (hx : x ∈ Z) : unipotentLieAutomorphism e x = x := by
  let A := e.toLinearEquiv.toLinearMap
  let T := (Z).incl.toLinearMap
  have ht : A.comp T = T.comp (1 : End ℝ Z) :=
    LinearMap.ext fun z => h z z.2
  have h1 : jordanSemisimplePart (1 : End ℝ Z) = 1 :=
    jordanSemisimplePart_eq_of_decomposition 1 0 1 (by simp) Module.End.isSemisimple_id
      (Commute.zero_left _) (zero_add _).symm
  have hc := LinearMap.congr_fun (jordanSemisimplePart_intertwines T ht) (⟨x, hx⟩ : Z)
  rw [h1] at hc
  have hs : semisimpleLieAutomorphism e x = x := hc
  exact (semisimpleLieAutomorphism e).injective
    ((semisimpleLieAutomorphism e).apply_symm_apply (e x) |>.trans ((h x hx).trans hs.symm))

end Reductive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Ad(" a ")" => groupTangentConjugation I a

/-- A factorization by an element realizing the semisimple adjoint part
and the exponential of a fixed, adjoint-nilpotent derived direction. -/
def HasHarishChandraAdjointJordanDecomposition (g : G) : Prop :=
  ∃ (a : G) (X : 𝔤), X ∈ derivedSeries ℝ 𝔤 1 ∧
    (Ad(a)).toLinearMap = jordanSemisimplePart (Ad(g)).toLinearMap ∧
    IsNilpotent (ad ℝ 𝔤 X) ∧ (Ad(a)) X = X ∧ g = a * boundarylessExponential I X

set_option maxHeartbeats 2400000 in
/-- The multiplicative Jordan factors of the adjoint operator lift to
the semisimple element and an exponential in the original group. -/
theorem hasHarishChandraAdjointJordanDecomposition
    (hclass : IsHarishChandraClass (G := G) I) (g : G) :
    HasHarishChandraAdjointJordanDecomposition I g := by
  let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
  let e := groupTangentConjugationLieEquiv I g
  let S := semisimpleLieAutomorphism e
  let U := unipotentLieAutomorphism e
  let hU := isNilpotent_unipotentLieAutomorphism_sub_one e
  let D := unipotentLieAutomorphismLog U hU
  have hD (x : 𝔤) (hx : x ∈ center ℝ 𝔤) : D x = 0 :=
    unipotentLieAutomorphismLog_apply_eq_zero U hU
      (unipotentLieAutomorphism_apply_eq_self_of_fixes_center e
        (groupTangentConjugation_eq_self_of_mem_center I hclass.2.2.1 g) x hx)
  obtain ⟨Y, hY⟩ := exists_derived_ad_eq_of_annihilates_center D hD
  let X : 𝔤 := Y
  have hDC : Commute e.toLinearEquiv.toLinearMap D.toLinearMap :=
    commute_unipotentLieAutomorphismLog U hU (commute_unipotentLieAutomorphism e)
  have hgy : (Ad(g)) X = X := lieEquiv_apply_eq_self_of_commute_ad e Y (hY.symm ▸ hDC)
  have hNil : IsNilpotent (ad ℝ 𝔤 X) :=
    hY.symm ▸ isNilpotent_unipotentLieAutomorphismLog U hU
  let b : G := boundarylessExponential I X
  let M := continuousLieAdjoint (G := G) I X
  have hM : M.toLinearMap = D.toLinearMap := by
    apply LinearMap.ext
    intro y
    exact (continuousLieAdjoint_apply I X y).trans (LinearMap.congr_fun hY y)
  obtain ⟨d, hd⟩ := isNilpotent_unipotentLieAutomorphismLog U hU
  have hdM : M ^ d = 0 := by
    apply ContinuousLinearMap.coe_injective
    change ContinuousLinearMap.toLinearMapRingHom (M ^ d) = _
    rw [map_pow, ContinuousLinearMap.toLinearMapRingHom_apply]
    exact (congrArg (fun B : End ℝ 𝔤 => B ^ d) hM).trans hd
  have hb : (Ad(b)).toLinearMap = U.toLinearEquiv.toLinearMap := by
    have h := congrArg ContinuousLinearMap.toLinearMap
      (groupTangentConjugation_boundarylessOneParameterSubgroup I X (1 : ℝ))
    rw [one_smul] at h
    change (Ad(b)).toLinearMap = (NormedSpace.exp M).toLinearMap at h
    exact h.trans ((exp_toLinearMap_eq_sum_of_pow_eq_zero hdM).trans
      ((congrArg (fun B : End ℝ 𝔤 => ∑ i ∈ Finset.range d, (i.factorial : ℝ)⁻¹ • B ^ i) hM).trans
        (exp_sum_unipotentLieAutomorphismLog U hU hd)))
  let a := g * b⁻¹
  have hag : a * b = g := by simp [a]
  have hAb (z : 𝔤) : (Ad(b)) z = U z := LinearMap.congr_fun hb z
  have hSa : (Ad(a)).toLinearMap = S.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := U.surjective y
    change (Ad(a)) (U z) = S (U z)
    rw [← hAb z]
    have hmul : (Ad(a)) ((Ad(b)) z) = (Ad(g)) z := by
      rw [← ContinuousLinearMap.comp_apply, ← groupTangentConjugation_mul, hag]
    rw [hmul, hAb z]
    exact (LinearMap.congr_fun (semisimpleLieAutomorphism_mul_unipotentLieAutomorphism e) z).symm
  have hXb : (Ad(b)) X = X :=
    groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I X X 1 (lie_self X)
  have hXa : (Ad(a)) X = X := by
    calc
      (Ad(a)) X = (Ad(a)) ((Ad(b)) X) := congrArg (Ad(a)) hXb.symm
      _ = (Ad(a * b)) X :=
        congrArg (fun A : E →L[ℝ] E => A X) (groupTangentConjugation_mul I a b).symm
      _ = X := hag ▸ hgy
  exact ⟨a, X, Y.2, hSa.trans (semisimpleLieAutomorphism_toLinearMap e), hNil, hXa, hag.symm⟩

end Langlands.Archimedean
