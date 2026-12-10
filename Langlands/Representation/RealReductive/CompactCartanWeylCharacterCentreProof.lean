import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreStatement
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # Equality of shifted compact Cartan characters on the centre -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem hasDerivAt_complexAdjoint_coefficient (φ : R.complexLieAlgebra →ₗ[ℂ] ℂ)
    (X : R.lieAlgebra) (t : ℝ) (Y : R.complexLieAlgebra) :
    HasDerivAt (fun s : ℝ => φ (R.complexAdjoint (R.exp (s • X)) Y))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] X, R.complexAdjoint (R.exp (t • X)) Y⁆) t := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Y =>
    let L : R.lieAlgebra →ₗ[ℝ] ℂ :=
      (φ.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra a)
    have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (R.hasDerivAt_adjoint_exp_smul_apply X Y t)
    change HasDerivAt (fun s => φ (a ⊗ₜ[ℝ] R.adjoint (R.exp (s • X)) Y))
      (φ (a ⊗ₜ[ℝ] ⁅X, R.adjoint (R.exp (t • X)) Y⁆)) t at h
    simpa only [R.complexAdjoint_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul] using h
  | add Y Z hY hZ =>
    rw [map_add, LieRing.lie_add, map_add]
    convert hY.add hZ using 1
    funext s
    simp only [map_add, Pi.add_apply]

private theorem complexAdjoint_eq_self_of_mem_center {g : G} (hg : g ∈ Subgroup.center G)
    (Y : R.complexLieAlgebra) : R.complexAdjoint g Y = Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Y => rw [R.complexAdjoint_tmul, R.adjoint_eq_self_of_mem_center hg]
  | add Y Z hY hZ => rw [map_add, hY, hZ]

private theorem exp_root_eq_one_of_mem_center (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (X : 𝔱)
    (hX : R.exp (X : R.lieAlgebra) ∈ Subgroup.center G) :
    Complex.exp (α X) = 1 := by
  obtain ⟨Y, hY, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hY₀
  let f (t : ℝ) : ℂ := φ (R.complexAdjoint (R.exp (t • (X : R.lieAlgebra))) Y)
  have hf (t : ℝ) : HasDerivAt f (α X * f t) t := by
    let g := R.exp (t • (X : R.lieAlgebra))
    have hg : g ∈ R.compactCartanSubgroup 𝔱 :=
      (compactCartanCharacterData R 𝔱 h𝔱).1 (t • X)
    have hFix : R.adjoint g X = X := hg.2 X X.2
    have hBracket : ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), R.complexAdjoint g Y⁆ =
        α X • R.complexAdjoint g Y := by
      have h := congrArg (R.complexAdjoint g) ((R.mem_rootSpace 𝔱).mp hY X)
      simpa only [LieEquiv.map_lie, R.complexAdjoint_tmul, hFix, map_smul] using h
    have h := hasDerivAt_complexAdjoint_coefficient φ (X : R.lieAlgebra) t Y
    change HasDerivAt f (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), R.complexAdjoint g Y⁆) t at h
    rwa [hBracket, map_smul, smul_eq_mul] at h
  let v (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (-α X)) * f t
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have he : HasDerivAt (fun s : ℝ => (s : ℂ) * (-α X)) (-α X) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-α X)
    convert he.cexp.mul (hf t) using 1
    ring
  have hFixY := complexAdjoint_eq_self_of_mem_center (R := R) hX Y
  have h1 : f 1 = 1 := by simpa only [f, one_smul, hFixY] using hφ
  have h0 : f 0 = 1 := by
    simp only [f, zero_smul, R.exp_zero, map_one]
    exact hφ
  have hEq := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) 1 0
  have hNeg : Complex.exp (-α X) = 1 := by
    simpa [v, h1, h0] using hEq
  rw [Complex.exp_neg] at hNeg
  simpa using congrArg Inv.inv hNeg

set_option maxHeartbeats 600000 in
private theorem exp_weyl_rho_sub_eq_one (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hReg : R.IsRegularParameter 𝔱 lam)
    {g : G} (hg : R.conjSubalgebra g 𝔱 = 𝔱) (X : 𝔱)
    (hX : R.exp (X : R.lieAlgebra) ∈ Subgroup.center G) :
    let ρ := RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)
    Complex.exp (ρ (RealReductiveGroup.cartanAdjointInv hg X) - ρ X) = 1 := by
  classical
  let Δ := R.positiveRootsOfForm 𝔱 lam
  have hData := compactCartanCharacterData R 𝔱 h𝔱
  have hSys : R.IsPositiveSystem 𝔱 Δ := hData.2.2.2.1 lam hReg
  have hF : Δ.Finite := hData.2.2.1.subset fun α hα =>
    RealReductiveGroup.IsPositiveSystem.isRoot R 𝔱 hSys hα
  let Q := hF.toFinset
  obtain ⟨Y, hY, hΔ⟩ := hSys
  have hQ (α : 𝔱 →ₗ[ℝ] ℂ) : α ∈ Q ↔ R.IsRoot 𝔱 α ∧ 0 < (α Y).im := by
    change α ∈ hF.toFinset ↔ _
    rw [Set.Finite.mem_toFinset, hΔ]
    rfl
  have hPos : R.IsCartanPositiveSystem 𝔱 Q := by
    refine ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hab => ?_⟩
    · constructor
      · intro hα
        have hPure := compactCartanRootNegation R 𝔱 h𝔱 α hα
        have him : (α Y).im ≠ 0 := by
          intro h
          apply hY α hα
          exact Complex.ext (by simpa using hPure.1 Y) (by simpa using h)
        rcases lt_or_gt_of_ne him with h | h
        · exact Or.inr ((hQ (-α)).mpr ⟨hPure.2, by simpa using neg_pos.mpr h⟩)
        · exact Or.inl ((hQ α).mpr ⟨hα, h⟩)
      · rintro (ha | ha)
        · exact (hQ α).mp ha |>.1
        · have h := (compactCartanRootNegation R 𝔱 h𝔱 (-α) ((hQ (-α)).mp ha).1).2
          change R.IsRoot 𝔱 α
          simpa only [neg_neg] using h
    · have h := ((hQ (-α)).mp hn).2
      exact (lt_asymm ((hQ α).mp ha).2) (by simpa using h)
    · apply (hQ (α + β)).mpr
      exact ⟨hab, by simpa using add_pos ((hQ α).mp ha).2 ((hQ β).mp hb).2⟩
  let Q' := Q.image (R.cartanRootTransport hg)
  have hPos' : R.IsCartanPositiveSystem 𝔱 Q' := R.isCartanPositiveSystem_image_transport hg hPos
  have hProd := RealReductiveGroup.prod_mul_prod_sdiff_sq hPos hPos hPos'
    (fun α => Multiplicative.ofAdd (α X)) (fun α _ => by simp)
  have hSum : (∑ α ∈ Q, α X) + (∑ α ∈ Q' \ Q, α X) + (∑ α ∈ Q' \ Q, α X) =
      ∑ α ∈ Q', α X := by
    simpa [pow_two, add_assoc] using congrArg Multiplicative.toAdd hProd
  have hImage : (∑ α ∈ Q', α X) = ∑ α ∈ Q, α (RealReductiveGroup.cartanAdjointInv hg X) := by
    change (∑ α ∈ Q.image (R.cartanRootTransport hg), α X) = _
    rw [Finset.sum_image (RealReductiveGroup.cartanRootTransport_injective hg).injOn]
    rfl
  have hRho (Z : 𝔱) : RealReductiveGroup.rho Δ Z = (2⁻¹ : ℂ) * ∑ α ∈ Q, α Z := by
    rw [RealReductiveGroup.rho, finsum_mem_eq_finite_toFinset_sum _ hF]
    simp [Q, smul_eq_mul]
  have hDiff : RealReductiveGroup.rho Δ (RealReductiveGroup.cartanAdjointInv hg X) -
      RealReductiveGroup.rho Δ X = ∑ α ∈ Q' \ Q, α X := by
    rw [hImage] at hSum
    rw [hRho, hRho]
    linear_combination (2⁻¹ : ℂ) * hSum.symm
  change Complex.exp (RealReductiveGroup.rho Δ (RealReductiveGroup.cartanAdjointInv hg X) -
    RealReductiveGroup.rho Δ X) = 1
  rw [hDiff, Complex.exp_sum]
  exact Finset.prod_eq_one fun α hα =>
    exp_root_eq_one_of_mem_center h𝔱 (hPos'.isCartanRoot (Finset.mem_sdiff.mp hα).1) X hX

/-- The value at a central element is unchanged by a Weyl shift. -/
theorem compactCartanWeylCharacterCentre (R : RealReductiveGroup 𝔸 G) :
    CompactCartanWeylCharacterCentreStatement R := by
  intro hExp 𝔱 h𝔱 lam hReg B ρ n hn χ ξ hχ hξ b hb
  obtain ⟨X, hX⟩ := hExp 𝔱 h𝔱 b
  have hPres := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have hg : R.conjSubalgebra (n : G) 𝔱 = 𝔱 := by
    ext Y
    rw [RealReductiveGroup.conjSubalgebra, LieSubalgebra.mem_map]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact hPres n n.2 Z hZ
    · intro hY
      exact ⟨R.adjoint (n : G)⁻¹ Y, hn Y hY, R.adjoint_adjoint_inv n Y⟩
  let Y := RealReductiveGroup.cartanAdjointInv hg X
  have hEx : (b : G) = R.exp (Y : R.lieAlgebra) := by
    change (b : G) = R.exp (R.adjoint (n : G)⁻¹ (X : R.lieAlgebra))
    rw [R.exp_adjoint_eq, hX, inv_inv,
      Subgroup.mem_center_iff.mp hb ((n : G)⁻¹), mul_assoc, inv_mul_cancel, mul_one]
  have hρ := exp_weyl_rho_sub_eq_one h𝔱 hReg hg X (hX.symm ▸ hb)
  apply Units.ext
  rw [hξ X b hX.symm, hχ Y b hEx]
  change Complex.exp (lam Y - ρ X) = Complex.exp (lam Y - ρ Y)
  rw [show lam Y - ρ X = (lam Y - ρ Y) + (ρ Y - ρ X) by ring, Complex.exp_add, hρ, mul_one]

end Langlands.RealReductive
