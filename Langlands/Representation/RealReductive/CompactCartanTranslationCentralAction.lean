import Langlands.Representation.RealReductive.CompactCartanTranslationNonzero

/-! # Scalar central action on the compact Cartan translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra LieModule _root_.Polynomial
open scoped TensorProduct

universe u v w s

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The product of shifted central factors, indexed by a finite Cartan weight basis.
Repeated weights contribute with their multiplicities. -/
def compactCartanTensorWeightPolynomial (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (seed : W) {I : Type*} [Fintype I] (wt : I → W)
    (z : R.envelopingCenter) : Polynomial ℂ :=
  ∏ i, (X - C (R.compactCartanCentralCharacter h𝔱 hΔ (seed + wt i) z))

open private isRealRegular_of_sortedWeightBasis from
  Langlands.Representation.RealReductive.CompactCartanShiftSpectrum

/-- Evaluating the shifted weight polynomial at the tensor's central operator gives zero. -/
theorem aeval_compactCartanTensorWeightPolynomial_eq_zero
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (seed : W)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ seed))
    {I : Type*} [Fintype I] (b : Module.Basis I ℂ F) (wt : I → W)
    (hwt : ∀ i, b i ∈ R.compactCartanWeightSpace dF (wt i)) (z : R.envelopingCenter) :
    aeval (UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (z : U))
      (R.compactCartanTensorWeightPolynomial h𝔱 hΔ seed wt z) = 0 := by
  have hchamber := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hchamber
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let hC : IsSplitCartan H := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱.1
  let ν := R.complexCartanForm (seed - rho Δ)
  have hν (c : R.envelopingCenter) (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (c : U) v =
      S.highestWeightCharacter hC.isLieAbelian ν c • v := by
    have he : R.compactCartanCentralCharacter h𝔱 hΔ seed =
        S.highestWeightCharacter hC.isLieAbelian ν :=
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb _
    rw [hV c, he, Algebra.algebraMap_eq_smul_one]
    rfl
  let η (i : I) := R.complexCartanForm (wt i)
  have heigen (i : I) (Y : H) : dF Y (b i) = η i Y • b i :=
    mem_lieHomWeightSpace.mp (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (wt i) ▸ hwt i) Y
  have hweights (i : I) : ν + η i = R.complexCartanForm (seed + wt i - rho Δ) := by
    change R.complexCartanLinearExtension (seed - rho Δ) + R.complexCartanLinearExtension (wt i) =
      R.complexCartanLinearExtension (seed + wt i - rho Δ)
    rw [← map_add]
    congr 1
    abel
  unfold compactCartanTensorWeightPolynomial
  simp_rw [R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb,
    ← hweights]
  exact aeval_prod_sub_highestWeightCharacter_eq_zero_of_centralAction S hC
    (isRealRegular_of_sortedWeightBasis R S) dV dF ν hν b η heigen
    (exists_perm_weightBasis b η heigen hC) z

private theorem eigenspace_of_annihilating_weight_polynomial {M : Type*}
    [AddCommGroup M] [Module ℂ M] {I : Type*} [Fintype I] (T : Module.End ℂ M)
    (a : I → ℂ) (i : I) (hsep : ∀ j, j ≠ i → a j ≠ a i)
    (hT : aeval T (∏ j, (X - C (a j))) = 0) {v : M} (hv : v ∈ T.maxGenEigenspace (a i)) :
    T v = a i • v := by
  classical
  let p := X - C (a i)
  let q := ∏ j ∈ Finset.univ.erase i, (X - C (a j))
  have hpq : aeval T (p * q) = 0 := by
    dsimp only [p, q]
    rw [Finset.mul_prod_erase Finset.univ (fun j => X - C (a j)) (Finset.mem_univ i)]
    exact hT
  obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace (a i) v).mp hv
  have hpn : (aeval T (p ^ n)) v = 0 := by
    simpa only [p, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hn
  have hC : IsCoprime (p ^ n) q := by
    apply IsCoprime.pow_left
    refine IsCoprime.prod_right fun j hj => ?_
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hsep j (Finset.ne_of_mem_erase hj)).symm).isUnit
  obtain ⟨r, s, hbez⟩ := hC
  have hw : (aeval T p) v = 0 := by
    have hmul : (r * p ^ n) * p + s * (p * q) = p := by
      calc
        _ = (r * p ^ n + s * q) * p := by ring
        _ = p := by rw [hbez, one_mul]
    rw [← hmul, mul_comm (r * p ^ n) p, map_add, map_mul, map_mul _ r, map_mul _ s, hpq]
    simp only [LinearMap.add_apply, Module.End.mul_apply, hpn, LinearMap.zero_apply, map_zero,
      add_zero]
  simpa only [p, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] using hw

open private exists_weightBasis_containing from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

set_option maxHeartbeats 600000 in
/-- The translation at an imaginary dominant compact Cartan parameter has scalar central
character if the finite factor's bottom weight has multiplicity one. -/
theorem hasSpecifiedInfinitesimalCharacter_compactCartanTranslation [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam μ : W}
    (him : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)))
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-μ) = ℂ ∙ f) :
    HasSpecifiedInfinitesimalCharacter R (R.compactCartanTranslationLieAction h𝔱 hΔ lam dV dF)
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) := by
  classical
  have hfw : f ∈ R.compactCartanWeightSpace dF (-μ) := hline.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨I, b, wt, i, hbi, hb⟩ := exists_weightBasis_containing R hf hfw hF.1
  let : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  have hwi : wt i = -μ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i) := hbi ▸ hb i
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (j : I) (hj : wt j = -μ) : j = i := by
    by_contra hn
    have hmem : b j ∈ ℂ ∙ f := hline ▸ hj ▸ hb j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun y => b.repr y j) ha
    simp [← hbi, Finsupp.single_eq_of_ne hn] at he
  let χ (j : I) := R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ + wt j)
  let χ₀ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  have hχ : χ i = χ₀ := by simp [χ, χ₀, hwi]
  let Ω := R.traceCasimir
  have hΩ (j : I) (hj : j ≠ i) : χ j Ω ≠ χ i Ω := by
    obtain ⟨roots, hroots, hjw⟩ := hF.2 (wt j) (fun h =>
      b.ne_zero j ((Submodule.mem_bot ℂ).mp (h ▸ hb j)))
    have hne : roots ≠ [] := fun h => hj (hindex j (by simpa only [h, List.sum_nil, add_zero] using hjw))
    have hlt := R.rootPairing_self_lt_add_sum_positive h𝔱 hΔ hdom roots hroots hne
    have hsum (X : 𝔱) : ((lam + roots.sum) X).re = 0 := by
      let evalRe : W →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ X
      suffices evalRe roots.sum = 0 by simpa [evalRe, him]
      rw [map_list_sum]
      apply List.sum_eq_zero
      intro r hr
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hr
      exact (compactCartanRootNegation R 𝔱 h𝔱 α (hΔ.isRoot R 𝔱 (hroots α hα))).1 X
    have hshift : lam + μ + wt j = lam + roots.sum := by rw [hjw]; abel
    intro he
    rw [hχ] at he
    change R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ + wt j) R.traceCasimir =
      R.compactCartanCentralCharacter h𝔱 hΔ lam R.traceCasimir at he
    rw [hshift, R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ hsum,
      R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ him] at he
    have hre := congrArg Complex.re he
    simp only [compactCartanCasimirValue, Complex.ofReal_re, sub_left_inj] at hre
    exact hlt.ne hre.symm
  let T (z : R.envelopingCenter) := UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (z : U)
  let E := R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF
  have hscalar (z : R.envelopingCenter) (hsep : ∀ j, j ≠ i → χ j z ≠ χ i z) (x : E) :
      T z x = χ₀ z • (x : V ⊗[ℂ] F) := by
    rw [← hχ]
    have hp := R.aeval_compactCartanTensorWeightPolynomial_eq_zero h𝔱 hΔ (lam + μ) dV dF hV b wt hb z
    have hx : (x : V ⊗[ℂ] F) ∈ (T z).maxGenEigenspace (χ i z) := by
      rw [hχ]
      exact (Submodule.mem_iInf _).mp x.property z
    exact eigenspace_of_annihilating_weight_polynomial (T z) (fun j => χ j z) i hsep hp hx
  have hT (z : R.envelopingCenter) (x : E) : T z x = χ₀ z • (x : V ⊗[ℂ] F) := by
    let bad (j : I) := -(χ j Ω - χ i Ω) / (χ j z - χ i z)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (Finset.univ.image bad))
    have hc₀ : c ≠ 0 := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hsep (j : I) (hj : j ≠ i) : χ j (Ω + c • z) ≠ χ i (Ω + c • z) := by
      intro he
      simp only [map_add, map_smul, smul_eq_mul] at he
      have hd : χ j z - χ i z ≠ 0 := by
        intro h
        rw [sub_eq_zero.mp h, add_left_inj] at he
        exact hΩ j hj he
      apply hc (Finset.mem_insert_of_mem ?_)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      change -(χ j Ω - χ i Ω) / (χ j z - χ i z) = c
      apply (div_eq_iff hd).mpr
      linear_combination -he
    have he := hscalar (Ω + c • z) hsep x
    change UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) ((Ω + c • z : R.envelopingCenter) : U) x = _ at he
    simp only [Subalgebra.coe_add, Subalgebra.coe_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, add_smul, smul_eq_mul] at he
    rw [show UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (Ω : U) x = χ₀ Ω •
      (x : V ⊗[ℂ] F) from hscalar Ω hΩ x, add_right_inj, ← smul_smul] at he
    exact smul_right_injective _ hc₀ he
  intro z
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hLift (u : U) : ∀ x : E, ((UniversalEnvelopingAlgebra.lift ℂ
      (R.compactCartanTranslationLieAction h𝔱 hΔ lam dV dF) u x : E) : V ⊗[ℂ] F) =
      UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) u x := by
    have hu : u ∈ Algebra.adjoin ℂ (Set.range (UniversalEnvelopingAlgebra.ι ℂ : L → U)) := by
      rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
      trivial
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨Y, rfl⟩ := hu
      intro x
      simp only [UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    | algebraMap c =>
      intro x
      simp [Algebra.algebraMap_eq_smul_one]
    | add u v _ _ hu hv =>
      intro x
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hu, hv]
    | mul u v _ _ hu hv =>
      intro x
      simp only [map_mul, Module.End.mul_apply, hu, hv]
  rw [hLift, hT]
  simp [χ₀, Algebra.algebraMap_eq_smul_one]

end Langlands.RealReductive.RealReductiveGroup
