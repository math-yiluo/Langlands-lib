import Langlands.Endoscopy.TransferFactor.ArchNormalizationStatements

/-! # Squaring the Whittaker scalar at infinite places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.LocalFactor.Archimedean

namespace Langlands.Endoscopy.TransferFactor.Arch.Whittaker

universe u

private theorem det_involution {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (hf : f ^ 2 = 1) :
    LinearMap.det f = (-1 : ℂ) ^ Module.finrank ℂ (f.eigenspace (-1)) := by
  let P := f.eigenspace 1
  let N := f.eigenspace (-1)
  have hs (x : V) : f (f x) = x := by
    rw [pow_two] at hf
    exact DFunLike.congr_fun hf x
  have pos (x : P) : f x = x := by simpa using Module.End.mem_eigenspace_iff.mp x.property
  have neg (x : N) : f x = -x.val := by simpa using Module.End.mem_eigenspace_iff.mp x.property
  have hc : IsCompl P N := by
    constructor
    · exact f.disjoint_genEigenspace (show (1 : ℂ) ≠ -1 by norm_num) 1 1
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(2⁻¹ : ℂ) • (x + f x), ?_, (2⁻¹ : ℂ) • (x - f x), ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, map_smul, map_add, hs, add_comm, one_smul]
      · rw [Module.End.mem_eigenspace_iff, map_smul, map_sub, hs, neg_smul, one_smul,
          ← smul_neg, neg_sub]
      · module
  let e : (P × N) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl P N hc
  let g := LinearMap.prodMap (LinearMap.id : P →ₗ[ℂ] P) ((-1 : ℂ) • (LinearMap.id : N →ₗ[ℂ] N))
  have hfg : f = e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩, rfl⟩ := e.surjective x
    change f (e (y,z)) = e (g (e.symm (e (y,z))))
    rw [e.symm_apply_apply]
    simp [g, e, Submodule.coe_prodEquivOfIsCompl', map_add, pos, neg]
  change LinearMap.det f = (-1 : ℂ) ^ Module.finrank ℂ N
  rw [hfg, LinearMap.det_conj]
  simp only [g, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one, one_mul]

private theorem det_action {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (d : GaloisPinningData F K G) (σ : K ≃ₐ[F] K) (h : σ ^ 2 = 1) :
    LinearMap.det (action d σ) = (-1 : ℂ) ^ signMultiplicity d σ := by
  let := (TorusSurjectionIsogenySection.characterLattice_free_finite d.isSplitTorus).2
  exact det_involution (action d σ) (by rw [← map_pow, h, map_one])

private theorem sign_sq (a : ℝˣ) : (Complex.I * (realSign a : ℂ)) ^ 2 = -1 := by
  have h : ((a : ℝ) / |(a : ℝ)|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero _ a.ne_zero)]
  rw [mul_pow, Complex.I_sq, coe_realSign, ← Complex.ofReal_pow, h, Complex.ofReal_one, mul_one]

/-- The square of the common Whittaker multiplier equals the virtual determinant. -/
theorem epsilonSign : EpsilonSignStatement.{u} := by
  intro F K _ _ _ _ _ ψ G H _ _ dG dH
  cases ψ with
  | complex => simp [determinant, epsilon, AdditiveData.conjugation]
  | real e a σ _ hs =>
    dsimp only [determinant, epsilon, AdditiveData.conjugation]
    rw [det_action dG σ hs, det_action dH σ hs]
    constructor
    · rw [div_pow, pow_right_comm, pow_right_comm _ (signMultiplicity dH σ), sign_sq]
    · rw [← sq_eq_one_iff, div_pow, pow_right_comm, pow_right_comm _ (signMultiplicity dH σ)]
      simp

end Langlands.Endoscopy.TransferFactor.Arch.Whittaker
