import Langlands.Endoscopy.TransferFactor.SUElementUniqueness

/-! # A projection on the geometric cocharacter lattice of the relative torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]

/-- The map `(a,b) ↦ φ a + b` descends integrally to `X_*(U)` for any
geometric conjugation `φ`. Equivariance of `φ` is not required. -/
theorem projection {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : AlgebraicFundamentalGroup.Choice F G) {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (left : (choiceWithTorus a i hi).scTorus ⟶ U) (right : (choiceWithTorus a i' hi').scTorus ⟶ U)
    (hq : IsInvariantQuotient F K (choiceWithTorus a i hi).scInclusion
      (choiceWithTorus a i' hi').scInclusion left right)
    (φ : (choiceWithTorus a i hi).scLattice K →+ (choiceWithTorus a i' hi').scLattice K)
    (x : affinePoints a.cover (CommAlgCat.of F K))
    (hx : ∀ ν (w : Kˣ), scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval (φ ν) w) =
      x * scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) * x⁻¹) :
    ∃ p : Ylat F K U →ₗ[ℤ] (choiceWithTorus a i' hi').scLattice K,
      (∀ ν, p (latticeMap left ν) = φ ν) ∧ (∀ ν', p (latticeMap right ν') = ν') ∧
      ∀ m ν (n : ℤ), n ≠ 0 → n • m = latticeMap right (φ ν) - latticeMap left ν → p m = 0 := by
  have hT := (choiceWithTorus a i hi).scPreimage_isTorus
  have hR : IsTorus (choiceWithTorus a i' hi').scTorus.toGrp := (choiceWithTorus a i' hi').scPreimage_isTorus
  have key (ν : (choiceWithTorus a i hi).scLattice K)
      (ν' : (choiceWithTorus a i' hi').scLattice K) (w : Kˣ)
      (h : cocharacterEval (latticeMap left ν + latticeMap right ν') w = 1) :
      cocharacterEval (φ ν + ν') w = 1 := by
    rw [cocharacterEval_add, ← affinePointsTarget_cocharacterEval,
      ← affinePointsTarget_cocharacterEval] at h
    obtain ⟨z, hz, hz'⟩ := (hq.kernel _ _).mp h
    change scTorusPoints F K (choiceWithTorus a i hi) (cocharacterEval ν w) = z.val⁻¹ at hz
    change scTorusPoints F K (choiceWithTorus a i' hi') (cocharacterEval ν' w) = z.val at hz'
    apply scTorusPoints_injective F K (choiceWithTorus a i' hi')
    rw [cocharacterEval_add, map_mul, hx, hz, hz', map_one,
      Subgroup.mem_center_iff.mp (inv_mem z.2) x, mul_inv_cancel_right, inv_mul_cancel]
  obtain ⟨n, hn, s₁, s₂, hP⟩ := exists_section_nsmul_of_onto hT hR hq.isTorus left right hq.onto
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let Q : Ylat F K U →ₗ[ℤ] (choiceWithTorus a i' hi').scLattice K :=
    φ.toIntLinearMap ∘ₗ s₁ + s₂
  -- A section up to n suffices since Q y vanishes on the n-th roots of unity.
  have hdiv (y : Ylat F K U) : ∃ m, Q y = (n : ℤ) • m := by
    exact exists_eq_zsmul_of_cocharacterEval_eq_one hR ⟨n, hn⟩ (Q y)
      (fun w hw => key (s₁ y) (s₂ y) w (by
        change w ^ n = 1 at hw
        rw [hP, natCast_zsmul, cocharacterEval_eq_one_of_pow _ hw]))
  choose p hp using hdiv
  have hinj := ylat_smul_injective (K := K) hR hn'
  let P : Ylat F K U →ₗ[ℤ] (choiceWithTorus a i' hi').scLattice K :=
    AddMonoidHom.toIntLinearMap {
      toFun := p
      map_zero' := hinj (by change (n : ℤ) • p 0 = (n : ℤ) • (0 : _); rw [← hp, map_zero, smul_zero])
      map_add' := fun y z => hinj (by
        change (n : ℤ) • p (y + z) = (n : ℤ) • (p y + p z)
        rw [← hp, map_add, hp, hp, smul_add]) }
  have hPQ (ν : (choiceWithTorus a i hi).scLattice K)
      (ν' : (choiceWithTorus a i' hi').scLattice K) :
      P (latticeMap left ν + latticeMap right ν') = φ ν + ν' := by
    let y := latticeMap left ν + latticeMap right ν'
    have h0 : φ (s₁ y - (n : ℤ) • ν) + (s₂ y - (n : ℤ) • ν') = 0 := by
      apply cocharacterEvalHom_injective hR
      ext w : 1
      rw [cocharacterEvalHom_zero]
      apply key
      rw [map_sub, map_sub, map_zsmul, map_zsmul, sub_add_sub_comm, hP, ← smul_add,
        show latticeMap left ν + latticeMap right ν' = y from rfl, sub_self, cocharacterEval_zero]
    rw [map_sub, map_zsmul, sub_add_sub_comm, sub_eq_zero, ← smul_add] at h0
    apply hinj
    change (n : ℤ) • p y = (n : ℤ) • (φ ν + ν')
    rw [← hp]
    exact h0
  have hl (ν) : P (latticeMap left ν) = φ ν := by simpa using hPQ ν 0
  have hr (ν') : P (latticeMap right ν') = ν' := by simpa using hPQ 0 ν'
  refine ⟨P, hl, hr, fun m ν k hk he => ylat_smul_injective (K := K) hR hk ?_⟩
  change k • P m = k • (0 : _)
  rw [← map_zsmul, he, map_sub, hr, hl, sub_self, smul_zero]

end Langlands.Endoscopy.TransferFactor.Weil.LS
