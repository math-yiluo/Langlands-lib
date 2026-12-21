import Langlands.Endoscopy.Weighted.CoverLieTransfer
import Langlands.Endoscopy.Weighted.HyperspecialExponentialProof

/-! # Detecting integrality on the covering Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential

open GroupScheme GroupScheme.Lie IntegralExponential CharZeroLocalField
open scoped GroupScheme.Lie.FieldLie

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}

/-- The reverse bracket criterion only needs odd residue characteristic.
This is the denominator argument of `HyperspecialExponential.Lie`. -/
private theorem mem_of_bracket (hN : IsReductive N.group)
    (h₂ : (2 : AlgebraicClosure (ResidueField ↥𝒪[F])) ≠ 0)
    {Y : Space H} (ht : IsTopNilpotent H Y)
    (had : ∀ Z ∈ lattice N, ⁅Y, Z⁆ ∈ lattice N) : Y ∈ lattice N := by
  let : LieRing N.LieModule := instAffineKernelLieRing
    (R := CommRingCat.of ↥𝒪[F]) N.group (A := CommRingCat.of ↥𝒪[F])
  obtain ⟨n, ρ, hρ⟩ := exists_faithful N hN
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥𝒪[F]
  obtain ⟨m, hm⟩ := exists_pow_mem (M := N) hN.smooth hπ ((GenericLie.equiv ↥𝒪[F] H).symm Y)
  have hx : ∃ x, modelTangent N x = ((π ^ m : ↥𝒪[F]) : F) • Y := by
    obtain ⟨x, hx⟩ := (N.mem_lieLattice _).mp hm
    refine ⟨x, ?_⟩
    unfold modelTangent
    rw [hx, GenericLie.smul_def, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  clear hm
  induction m with
  | zero =>
    rw [pow_zero, Subring.coe_one, one_smul] at hx
    exact hx
  | succ m ih =>
    obtain ⟨x, hx⟩ := hx
    have hr : ¬ IsUnit (π ^ (m + 1)) := by
      rw [pow_succ]
      exact fun h => hπ.not_isUnit (isUnit_of_mul_isUnit_right h)
    let k := AlgebraicClosure (ResidueField ↥𝒪[F])
    have hc (y : N.LieModule) : lieKernelMapLinear N.group (Algebra.ofId ↥𝒪[F] k) ⁅x, y⁆ = 0 := by
      obtain ⟨z, hz⟩ := (N.mem_lieLattice _).mp (had (modelTangent N y) ⟨y, rfl⟩)
      have hz' : modelTangent N z = ⁅Y, modelTangent N y⁆ := hz
      have he : ⁅x, y⁆ = π ^ (m + 1) • z := by
        apply modelTangent_injective N
        rw [modelTangent_bracket N ρ hρ, hx, smul_lie, modelTangent_smul, hz']
      rw [he, map_smulₛₗ]
      change algebraMap ↥𝒪[F] k (π ^ (m + 1)) • _ = _
      rw [nonunit_vanishes _ hr, zero_smul]
    have hz := fibre_zero ρ k h₂ hN hρ x hc (nilpotent_of_tendsto _ _ _ hr
      (by rw [← modelTangent_matrix N ρ, hx, map_smul]) (ht n (N.genericRep ρ)))
    obtain ⟨y, hy⟩ := divisible_of_matrix_zero (M := N) hN.smooth hπ ρ hρ x hz
    apply ih
    refine ⟨y, ?_⟩
    have hnz : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
    apply smul_right_injective (Space H) hnz
    dsimp only
    rw [← modelTangent_smul, hy, hx, pow_succ', Subring.coe_mul, mul_smul]

variable [CharZero F]

/-- Integrality of the exponential on the cover implies integrality of its
logarithm using the dimension bound inherited through the differential. -/
private theorem mem_of_exp (hG : IsConnectedReductive G) (hN : IsReductive N.group)
    (hb : WaldspurgerGroupBound F G) {i : H ⟶ G} (hi : Function.Injective (targetMapLinear i F))
    {Y : Space H} (ht : IsTopNilpotent H Y) {h : rationalPoints H}
    (hx : IsLieExponential H Y h) (hh : h ∈ N.integralPoints) : Y ∈ lattice N := by
  by_cases hy : Y = 0
  · rw [hy]
    exact ⟨0, map_zero N.lieMap⟩
  have : Smooth G.X.hom := hG.smooth
  have : Smooth H.X.hom := ((hN.isConnectedReductive_algebraMap F).of_iso N.genericIso.symm).smooth
  have hz := (map_ne_zero_iff _ hi).mpr hy
  apply mem_of_bracket hN (two_ne_zero hG hb hz) ht
  obtain ⟨c, hc⟩ := exists_coordinates N hN
  obtain ⟨e, -, he, hp⟩ := dimension_bound hb
  have hp' : Module.finrank F (Space H) * e + 1 < residueChar F :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right e
      (LinearMap.finrank_le_finrank_of_injective hi)) 1) hp
  let ρ := adjointRepresentation c
  have ha := integral_adjoint_of_mem N c hc
  apply (integral_differential_iff N c hc Y).mp
  apply (integral_iff (B := ρ.rationalMatrix h) (ht _ ρ) he hp' (hx _ ρ)).mpr
  exact ⟨ha h hh, by rw [← map_inv]; exact ha h⁻¹ (inv_mem hh)⟩

/-- Central differences do not affect the lattice test for topologically
nilpotent tangents, even when tested upstairs through the covering map. -/
theorem lattice_iff (hG : IsConnectedReductive G) (hH : IsSimplyConnected H)
    (hM : IsReductive M.group) (hN : IsReductive N.group)
    (hb : WaldspurgerGroupBound F G) {i : H ⟶ G} (hi : Function.Injective (targetMapLinear i F))
    (ih : N.Hom M i) (he : N.integralPoints = M.integralPoints.comap (rationalPoints.map i))
    {X : Space G} {Y : Space H} (hc : ∀ Z : Space G, ⁅X - targetMapLinear i F Y, Z⁆ = 0)
    (ht : IsTopNilpotent G X) : X ∈ lattice M ↔ Y ∈ lattice N := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨htY, h, hx⟩ := exists_exponential hH hb i hi hc ht
  have hXY : X ∈ lattice M ↔ targetMapLinear i F Y ∈ lattice M := by
    refine (mem_hyperspecialLattice_iff M hM hb ht).trans (Iff.trans ?_
      (mem_hyperspecialLattice_iff M hM hb (htY.map i)).symm)
    refine forall_congr' fun Z => ?_
    rw [sub_eq_zero.mp ((sub_lie _ _ _).symm.trans (hc Z))]
  refine hXY.trans ⟨fun hy => mem_of_exp hG hN hb hi htY hx ?_, fun hy => ?_⟩
  · rw [he]
    exact (hyperspecialExponential F G hG M hM hb _ _ (htY.map i) (hx.map i)).mp hy
  · exact ih.map_lieLattice_le
      (Submodule.mem_map_of_mem (f := GenericLie.map ↥𝒪[F] i) hy)

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
