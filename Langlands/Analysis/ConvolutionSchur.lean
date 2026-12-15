import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Schur's lemma for relations between convolutions -/

noncomputable section
open scoped InnerProductSpace
open Langlands.Archimedean
namespace Langlands.Analysis

variable {G E ι : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (T : ι → E →L[ℂ] E) (D : ι → ι)

local notation "H" => WithLp 2 (E × E)

/-- The pairs `(x,y)` satisfying the weak derivative identity after every translation. -/
def convolutionRelation : Submodule ℂ H :=
  ⨅ (k : ι) (g : G), LinearMap.ker
    (((T (D k)).comp (π g)).comp (WithLp.fstL 2 ℂ E E) -
      ((T k).comp (π g)).comp (WithLp.sndL 2 ℂ E E)).toLinearMap

theorem mem_convolutionRelation (z : H) : z ∈ convolutionRelation π T D ↔
    ∀ k g, T (D k) (π g z.fst) = T k (π g z.snd) := by
  simp only [convolutionRelation, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ k g, T (D k) (π g z.fst) - T k (π g z.snd) = 0) ↔ _
  simp only [sub_eq_zero]

private def diagonalAction : G →* (H →L[ℂ] H) where
  toFun g := (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (((π g).comp (WithLp.fstL 2 ℂ E E)).prod ((π g).comp (WithLp.sndL 2 ℂ E E)))
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    apply (WithLp.equiv 2 (E × E)).injective
    change (π 1 z.fst, π 1 z.snd) = (z.fst,z.snd)
    rw [map_one]; rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro z
    apply (WithLp.equiv 2 (E × E)).injective
    change (π (g*h) z.fst,π (g*h) z.snd) = (π g (π h z.fst),π g (π h z.snd))
    rw [map_mul]; rfl

/-- A translated convolution identity forces differentiation of all the operators
by one common scalar on a topologically irreducible unitary representation. -/
theorem exists_convolution_scalar [CompleteSpace E]
    (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hi : IsTopologicallyIrreducible π)
    (hd : ∀ k l g x, T (D k) (π g (T l x)) = T k (π g (T (D l) x))) :
    ∃ a : ℂ, ∀ k x, T (D k) x = a • T k x := by
  let W := convolutionRelation π T D
  have hc : IsClosed (W : Set H) := by
    simp only [W, convolutionRelation, Submodule.coe_iInf]
    exact isClosed_iInter fun k => isClosed_iInter fun g => ContinuousLinearMap.isClosed_ker _
  have hstab (g : G) (z : H) (hz : z ∈ W) : diagonalAction π g z ∈ W := by
    apply (mem_convolutionRelation _ _ _ _).mpr
    intro k b
    have h := (mem_convolutionRelation _ _ _ _).mp hz k (b*g)
    rw [map_mul] at h
    exact h
  have hu' (g : G) (z w : H) : ⟪diagonalAction π g z, diagonalAction π g w⟫_ℂ = ⟪z,w⟫_ℂ := by
    change ⟪π g z.fst,π g w.fst⟫_ℂ + ⟪π g z.snd,π g w.snd⟫_ℂ = _
    rw [hu,hu]; rfl
  let : CompleteSpace W := hc.completeSpace_coe
  let P := W.starProjection
  let j : E →L[ℂ] H := (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] E))
  have hp (g : G) (x : E) : P (j (π g x)) = diagonalAction π g (P (j x)) := by
    have hj : j (π g x) = diagonalAction π g (j x) := by
      apply (WithLp.equiv 2 (E × E)).injective
      exact Prod.ext rfl (by change 0 = π g 0; rw [map_zero])
    rw [hj]
    exact starProjection_commutes_of_invariant _ W hc hstab hu' g _
  obtain ⟨a,ha⟩ := exists_eq_scalar_of_unitary_commute π hu hi
    ((WithLp.fstL 2 ℂ E E).comp (P.comp j)) (fun g => ContinuousLinearMap.ext fun x =>
      congrArg (fun z : H => z.fst) (hp g x))
  obtain ⟨b,hb⟩ := exists_eq_scalar_of_unitary_commute π hu hi
    ((WithLp.sndL 2 ℂ E E).comp (P.comp j)) (fun g => ContinuousLinearMap.ext fun x =>
      congrArg (fun z : H => z.snd) (hp g x))
  have hfst (x : E) : (P (j x)).fst = a • x := congrArg (fun S : E →L[ℂ] E => S x) ha
  have hsnd (x : E) : (P (j x)).snd = b • x := congrArg (fun S : E →L[ℂ] E => S x) hb
  by_cases h0 : a = 0
  · have hzero (x : E) : P (j x) = 0 := by
      have h := W.starProjection_inner_eq_zero (j x) (P (j x)) (W.starProjection_apply_mem _)
      rw [inner_sub_left] at h
      have hz : ⟪j x,P (j x)⟫_ℂ = 0 := by
        change ⟪x,(P (j x)).fst⟫_ℂ + ⟪(0 : E),(P (j x)).snd⟫_ℂ = 0
        rw [hfst,h0,zero_smul,inner_zero_right,inner_zero_left,add_zero]
      exact inner_self_eq_zero.mp ((sub_eq_zero.mp h).symm.trans hz)
    refine ⟨0,fun k x => ?_⟩
    rw [zero_smul]
    let y := T (D k) x
    let z : H := WithLp.toLp 2 (y,T (D (D k)) x)
    have hz : z ∈ W := (mem_convolutionRelation _ _ _ _).mpr (fun l g => hd l (D k) g x)
    have h := W.starProjection_inner_eq_zero (j y) z hz
    change ⟪j y - P (j y),z⟫_ℂ = 0 at h
    rw [hzero,sub_zero] at h
    change ⟪y,y⟫_ℂ + ⟪(0 : E),z.snd⟫_ℂ = 0 at h
    simpa only [inner_zero_left,add_zero,inner_self_eq_zero] using h
  refine ⟨a⁻¹ * b,fun k x => ?_⟩
  have h := (mem_convolutionRelation π T D (P (j x))).mp (W.starProjection_apply_mem _) k 1
  rw [map_one,one_apply_eq_self,one_apply_eq_self,hfst,hsnd,
    map_smul,map_smul] at h
  rw [mul_smul,← h,inv_smul_smul₀ h0]

open Langlands.TraceFormula.IsotypicTrace

/-- Version for one irreducible summand in a larger unitary representation. -/
theorem exists_convolution_scalar_on [CompleteSpace E]
    (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hd : ∀ k l g x, T (D k) (π g (T l x)) = T k (π g (T (D l) x)))
    (X : Submodule ℂ E) (hc : IsClosed (X : Set E)) (hne : X ≠ ⊥)
    (hs : ∀ g, ∀ x ∈ X, π g x ∈ X)
    (hi : ∀ W : Submodule ℂ E, W ≤ X → IsClosed (W : Set E) →
      (∀ g, ∀ x ∈ W, π g x ∈ W) → W = ⊥ ∨ W = X)
    (ht : ∀ k, ∀ x ∈ X, T k x ∈ X) :
    ∃ a : ℂ, ∀ k, ∀ x ∈ X, T (D k) x = a • T k x := by
  let : CompleteSpace X := hc.completeSpace_coe
  let U (k : ι) := ((T k).comp X.subtypeL).codRestrict X (fun x => ht k x x.property)
  obtain ⟨a,ha⟩ := exists_convolution_scalar (restrictAction π X hs) U D
    (restrictAction_inner π X hs hu)
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hne,restrictAction_irreducible π X hs hi⟩
    (fun k l g x => Subtype.ext (hd k l g x))
  exact ⟨a,fun k x hx => congrArg Subtype.val (ha k ⟨x,hx⟩)⟩

end Langlands.Analysis
