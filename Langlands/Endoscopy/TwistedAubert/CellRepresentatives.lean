import Langlands.Representation.Aubert.Twisted.StableCellLevel

/-! # Simultaneous representatives for an open-cell map -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Aubert.General MeasureTheory
universe u v w

namespace CellMap

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N U : Subgroup G}
    (d : IsSemidirectDecomposition P M N) (hn : IsClosed (N : Set G))
    (hu : IsClosed (U : Set G)) (hm : M ≤ Subgroup.normalizer (U : Set G))
    (X : SmoothRep.{0,u,max u v} ℂ M)

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- Each vector has a single representative computing its image, the image
of its twist and the images of all its Levi translates. -/
theorem representatives [CompactSpace (Induction.LeftQuotient P)]
    (hp : Continuous d.projection) (hd : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
    (hbal : ∀ m : M, HaarModulus.closedInverseHalfCharacter U hu M hm m =
      HaarModulus.closedHalfCharacter N hn P d.le_normalizer ⟨m, d.levi_le m.property⟩)
    (θ : G ≃ₜ* G) (hθ : Function.Involutive θ)
    (hP : ∀ x, x ∈ P ↔ θ x ∈ P) (hU : ∀ x, x ∈ U ↔ θ x ∈ U)
    (τ : Representation ℂ P X) (hτ : τ = inducingRepresentation d hn X)
    (S : Induction.SmoothFunctions P τ ≃ₗ[ℂ] Induction.SmoothFunctions P τ)
    (A : X ≃ₗ[ℂ] X)
    (hS : ∀ f x, Induction.eval P τ (S f) (θ x) = A (Induction.eval P τ f x))
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (q : Induction.SmoothFunctions P τ →ₗ[ℂ] V)
    (hq : ∀ (u : U) y, q (Induction.smoothInduced P τ u y) = q y) :
    ∃ L : X →ₗ[ℂ] V,
      (∀ t, ∃ y, L t = q y ∧ L (A t) = q (S y) ∧
        ∀ m : M, L (X.representation m t) =
          (HaarModulus.closedHalfCharacter N hn P d.le_normalizer
            ⟨m, d.levi_le m.property⟩ : ℂ) • q (Induction.smoothInduced P τ m y)) ∧
      ∀ y, (∀ g, Induction.eval P τ y g ≠ 0 → ∃ p ∈ P, ∃ u ∈ U, g = p * u) →
        ∃ t, L t = q y := by
  subst τ
  let τ := inducingRepresentation d hn X
  let Y := (normalizedInductionFunctor d hn).obj X
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let μ : Measure U := Measure.haar
  have hmod (m : M) : (HaarModulus.closedInverseHalfCharacter U hu M hm m : ℂ) *
      (HaarModulus.closedHalfCharacter N hn P d.le_normalizer ⟨m, d.levi_le m.property⟩ : ℂ) *
      (Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hu M hm) m : ℂ) = 1 := by
    rw [← hbal m, ← pow_two]
    have hs := congrArg (fun z : ℂˣ => (z : ℂ))
      (Jacquet.inverseHalfCharacter_sq (HaarModulus.closedRestrictCharacter U hu M hm) m)
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hs
    exact (congrArg (· * (Jacquet.complexCharacter
      (HaarModulus.closedRestrictCharacter U hu M hm) m : ℂ)) hs).trans
        (inv_mul_cancel₀ (Units.ne_zero _))
  let i := SmoothRep.hom ((oppositeCellUnit.{u,v} d hn hu hm μ hp hd hcof hmod).app X)
  let π := Jacquet.Localization.mk Y.representation U 1
  let Q := Jacquet.Localization.lift Y.representation U 1 q (by
    intro u y
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact hq u y)
  refine ⟨Q.comp i.toLinearMap, ?_, ?_⟩
  · intro t
    obtain ⟨W, hw⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hn) hp X t
    obtain ⟨W', hw'⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hn) hp X (A t)
    obtain ⟨K, hK, hf, hle, hk⟩ := Aubert.Twisted.exists_stable_level hθ hP hU hd hcof (W ⊓ W')
    have ht := hw K (le_trans hle inf_le_left)
    have ha := hw' K (le_trans hle inf_le_right)
    let y : Induction.SmoothFunctions P τ := cellFunction d hn X K hK t ht
    let z : Induction.SmoothFunctions P τ := cellFunction d hn X K hK (A t) ha
    have hy : S y = z := by
      apply Aubert.Twisted.smoothFunctions_ext
      intro g
      by_cases he : ∃ p : P, ∃ k : K, g = (p : G) * (k : G)
      · obtain ⟨p, k, rfl⟩ := he
        refine ((S y).1.2 p k).trans ?_
        erw [cellFunction_apply X K hK (A t) ha p k]
        apply congrArg
        let l : K := ⟨θ k, (hk _).mp k.property⟩
        have h := hS y l
        rw [show θ l = k.val from hθ k.val] at h
        have h1 := cellFunction_apply X K hK t ht 1 l
        rw [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at h1
        exact h.trans (congrArg A h1)
      · have he' : ¬ ∃ p : P, ∃ k : K, θ g = (p : G) * (k : G) := by
          rintro ⟨p, k, he'⟩
          apply he
          exact ⟨⟨θ p, (hP _).mp p.property⟩, ⟨θ k, (hk _).mp k.property⟩,
            (hθ g).symm.trans ((congrArg θ he').trans (map_mul θ _ _))⟩
        have h := hS y (θ g)
        rw [hθ g] at h
        erw [cellFunction_eq_zero X K hK (A t) ha g he]
        exact h.trans ((congrArg A (cellFunction_eq_zero X K hK t ht _ he')).trans (map_zero A))
    let c := (oppositeCellVolume μ K)⁻¹
    have hi : i t = π (c • y) := by
      erw [map_smul]
      exact oppositeCellUnit_app_apply d hn hu hm μ hp hd hcof hmod X K hK hf t ht
    have hi' : i (A t) = π (S (c • y)) := by
      erw [map_smul, hy, map_smul]
      exact oppositeCellUnit_app_apply d hn hu hm μ hp hd hcof hmod X K hK hf (A t) ha
    refine ⟨c • y, congrArg Q hi, congrArg Q hi', ?_⟩
    intro m
    change Q (i (X.representation m t)) = _
    erw [i.isIntertwining _ _ m t, hi, ← hbal m]
    exact map_smul Q _ (π (Y.representation m (c • y)))
  · intro y hy
    obtain ⟨t, ht⟩ := oppositeCellUnit_range.{u,v} d hn hu hm μ hp hd hcof hmod X y hy
    exact ⟨t, congrArg Q ht⟩

end CellMap
end Langlands.Endoscopy.TwistedAubert
