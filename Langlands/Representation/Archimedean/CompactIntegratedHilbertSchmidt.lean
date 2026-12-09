import Langlands.Representation.Archimedean.CompactCoefficientL2
import Langlands.Representation.Archimedean.CompactOrbitL2
import Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors
import Langlands.Representation.KFiniteDual

/-! # Hilbert–Schmidt estimates for compact group integration -/

noncomputable section

open MeasureTheory Submodule Langlands.Analysis
open scoped CompactlySupported InnerProductSpace ComplexConjugate Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

universe uG uE uH

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G)
  (e : E ≃L[ℂ] H)

local notation "σ" => e.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp π
local notation "σK" => MonoidHom.comp σ K.subtype
local notation "ρ" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp σK

/-- Every continuous irreducible matrix type of a subgroup has finite
multiplicity in the ambient representation, bounded by `C` times its dimension. -/
def HasCompactTypeMultiplicityBound (C : ℝ) : Prop :=
  ∀ d (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
    (Langlands.KFiniteDual.matrixRep τ).IsIrreducible →
    FiniteDimensional ℂ (intertwiners π K d τ) ∧
      (Module.finrank ℂ (intertwiners π K d τ) : ℝ) ≤ C * d

private theorem compactFamily_natCard_le
    (hcont : ∀ x : H, Continuous (fun k : K => ρ k x)) {C : ℝ}
    (hmult : HasCompactTypeMultiplicityBound π K C)
    {P : Submodule ℂ H} [FiniteDimensional ℂ P]
    (hP : IsIrreducibleSubrepresentation ρ P)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ P)) ℂ P)
    {I : Type*} (F : I → Submodule ℂ H) (horth : Pairwise (fun i j => F i ⟂ F j))
    (U : ∀ i, P ≃ₗᵢ[ℂ] F i)
    (hU : ∀ i (k : K) (x : P),
      (U i ⟨ρ k x, hP.2.2.1 k x x.2⟩ : H) = ρ k (U i x)) :
    Finite I ∧ (Nat.card I : ℝ) ≤ C * Module.finrank ℂ P := by
  classical
  let d := Module.finrank ℂ P
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP.2.1
  let j : Fin d := ⟨0, Module.finrank_pos⟩
  have : Nonempty (Fin d) := ⟨j⟩
  let τ : K →* Matrix (Fin d) (Fin d) ℂ := subspaceMatrixHom σ K b hP.2.2.1
  have hτ : Continuous τ := by
    apply continuous_matrix
    intro a c
    exact continuous_const.inner (hcont (b c))
  let τ' := Langlands.KFiniteDual.matrixRep τ
  have hτ' : τ'.IsIrreducible := by
    change IsSimpleOrder (Subrepresentation τ')
    have : Nontrivial (Subrepresentation τ') := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      exact (bot_ne_top : (⊥ : Submodule ℂ (Fin d → ℂ)) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule h)
    refine ⟨fun V => ?_⟩
    have hV := subspaceMatrixHom_irreducible b hP.2.2.1
      (fun S hSP hSi => by
        have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSP
        exact hP.2.2.2 S hSP S.closed_of_finiteDimensional hSi)
      V.toSubmodule (fun k x hx => V.apply_mem_toSubmodule k hx)
    rcases hV with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (show V.toSubmodule = (⊥ : Subrepresentation τ').toSubmodule from h))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (show V.toSubmodule = (⊤ : Subrepresentation τ').toSubmodule from h))
  let M := intertwiners π K d τ
  obtain ⟨hM, hbound⟩ := hmult d τ hτ hτ'
  have : FiniteDimensional ℂ M := hM
  let B : (Fin d → ℂ) →ₗ[ℂ] P :=
    (subspaceSynthesis b).codRestrict P (subspaceSynthesis_mem b)
  have hB (k : K) (x : Fin d → ℂ) :
      B (τ k *ᵥ x) = ⟨ρ k (B x), hP.2.2.1 k _ (B x).2⟩ :=
    Subtype.ext (apply_subspaceSynthesis (π := σ) (K := K) b hP.2.2.1 k x).symm
  let A (i : I) : M :=
    ⟨e.symm.toLinearEquiv.toLinearMap.comp ((F i).subtype.comp ((U i).toLinearMap.comp B)), by
      intro k x
      change e.symm (U i (B (τ k *ᵥ x)) : H) = π k (e.symm (U i (B x) : H))
      rw [hB, hU]
      exact e.symm_apply_apply _⟩
  let x₀ : Fin d → ℂ := Pi.single j 1
  have hB₀ : B x₀ = b j := by
    apply Subtype.ext
    change subspaceSynthesis b x₀ = _
    simp [subspaceSynthesis_apply, x₀, Pi.single_apply]
  let eval : M →ₗ[ℂ] H :=
    e.toLinearEquiv.toLinearMap.comp ((LinearMap.applyₗ x₀).comp M.subtype)
  have horth' : Orthonormal ℂ (fun i => (U i (b j) : H)) := by
    rw [orthonormal_iff_ite]
    intro i l
    by_cases h : i = l
    · subst l
      have hn : ‖(U i (b j) : H)‖ = 1 := ((U i).norm_map _).trans (b.orthonormal.norm_eq_one j)
      simp [inner_self_eq_norm_sq_to_K, hn]
    · rw [ite_eq_right h]
      exact (horth h).inner_eq (U i (b j)).2 (U l (b j)).2
  have heval (i : I) : eval (A i) = (U i (b j) : H) := by
    change e (e.symm (U i (B x₀) : H)) = _
    rw [e.apply_symm_apply, hB₀]
  have hli : LinearIndependent ℂ A :=
    LinearIndependent.of_comp eval (by simpa only [Function.comp_def, heval]
      using horth'.linearIndependent)
  have : Finite I := hli.finite
  let : Fintype I := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (by exact_mod_cast hli.fintype_card_le_finrank : (Fintype.card I : ℝ) ≤
    (Module.finrank ℂ M : ℝ)).trans hbound

variable (hσ : IsContinuousRepresentation
    ((e.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp π).comp K.subtype))

include hσ in
private theorem continuous_compactOrbit (x : H) : Continuous (fun k : K => ρ k x) :=
  hσ.comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : K => x)))

variable [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace H]

local notation "ν" => compactProbabilityHaar K
local notation "Wf" => integratedCompactSupportAction σK hσ ν

private theorem compactIntegration_coefficient_sq (f : C_c(K, ℂ)) (d : ℕ) (u v : H) :
    (d : ℝ) * ‖⟪u, Wf f v⟫_ℂ‖ ^ 2 =
      ‖⟪compactConjCoefficientL2 ρ (continuous_compactOrbit π K e hσ) d u v,
        compactContinuousToL2 f f.continuous⟫_ℂ‖ ^ 2 := by
  have hentry : ⟪u, Wf f v⟫_ℂ = ∫ k, f k * ⟪u, ρ k v⟫_ℂ ∂ν := by
    rw [integratedCompactSupportAction_apply]
    change (innerSL ℂ u) (∫ k, f k • σK k v ∂ν) = _
    rw [← (innerSL ℂ u).integral_comp_comm (integrable_compactSupport_action σK hσ ν f v)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => inner_smul_right _ _ _)
  have hp :
      ⟪compactConjCoefficientL2 ρ (continuous_compactOrbit π K e hσ) d u v,
        compactContinuousToL2 f f.continuous⟫_ℂ =
      (Real.sqrt d : ℂ) * ⟪u, Wf f v⟫_ℂ := by
    rw [L2.inner_def, hentry, ← integral_const_mul]
    refine integral_congr_ae ((compactConjCoefficientL2_ae ρ
      (continuous_compactOrbit π K e hσ) d u v).and
      (compactContinuousToL2_ae f f.continuous) |>.mono fun k ⟨hu, hf⟩ => ?_)
    dsimp only
    rw [hu, hf]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem norm_sq_compactIntegration_copy {P F : Submodule ℂ H}
    [FiniteDimensional ℂ P]
    (hP : ∀ (k : K) (x : H), x ∈ P → ρ k x ∈ P)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ P) (U : P ≃ₗᵢ[ℂ] F)
    (hU : ∀ (k : K) (x : P), (U ⟨ρ k x, hP k x x.2⟩ : H) = ρ k (U x))
    (f : C_c(K, ℂ)) (j : Fin d) :
    ‖Wf f (U (b j) : H)‖ ^ 2 = ∑ i : Fin d, ‖⟪(b i : H), Wf f (b j : H)⟫_ℂ‖ ^ 2 := by
  let g (k : K) : P := f k • ⟨ρ k (b j), hP k _ (b j).2⟩
  have hg : Integrable g ν := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact f.continuous.smul ((continuous_compactOrbit π K e hσ (b j)).subtype_mk _)
  let V := ∫ k, g k ∂ν
  have hV : (V : H) = Wf f (b j : H) := by
    change P.subtypeL (∫ k, g k ∂ν) = _
    rw [← P.subtypeL.integral_comp_comm hg, integratedCompactSupportAction_apply]
    rfl
  have hUV : (U V : H) = Wf f (U (b j) : H) := by
    let L := F.subtypeL.comp U.toLinearIsometry.toContinuousLinearMap
    change L (∫ k, g k ∂ν) = _
    rw [← L.integral_comp_comm hg, integratedCompactSupportAction_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change (U (f k • (⟨ρ k (b j), hP k _ (b j).2⟩ : P)) : H) = _
    rw [map_smul, Submodule.coe_smul, hU]
    rfl
  rw [← hUV]
  change ‖U V‖ ^ 2 = _
  rw [U.norm_map, ← b.sum_sq_norm_inner_right, ← hV]
  rfl

/-- In a Hilbert realization in which the compact subgroup acts isometrically,
the integrated compact action has square sums bounded by the multiplicity
constant times the squared Haar probability `L²` norm of the weight. The same
Hilbert basis works for every continuous compactly supported weight. -/
theorem exists_hilbertBasis_compactIntegration_bound
    (hρ : ∀ (k : K) (x : H), ‖ρ k x‖ = ‖x‖) {C : ℝ}
    (hmult : HasCompactTypeMultiplicityBound π K C) :
    ∃ (ι : Type uH) (b : HilbertBasis ι ℂ H),
      ∀ (f : C_c(K, ℂ)) (s : Finset ι),
        ∑ a ∈ s, ‖Wf f (b a)‖ ^ 2 ≤ max C 0 * ∫ k, ‖f k‖ ^ 2 ∂ν := by
  classical
  let hc := continuous_compactOrbit π K e hσ
  obtain ⟨A, hA, ho, hs⟩ := exists_orthogonal_irreducible_family_of_compact ρ hρ hc
  let S := subspaceUnitarySetoid (A := A) (boundedAction ρ hρ)
    (fun P hP => (hA P hP).1.2.2.1)
  let T := Quotient S
  let classify : A → T := Quotient.mk S
  let P (t : T) : Submodule ℂ H := (Quotient.out t : A).1
  have hP (t : T) : IsIrreducibleSubrepresentation ρ (P t) :=
    (hA _ (Quotient.out t : A).2).1
  have : ∀ t, FiniteDimensional ℂ (P t) := fun t => (hA _ (Quotient.out t : A).2).2
  have hout (t : T) : classify (Quotient.out t) = t := Quotient.out_eq t
  have hne ⦃t s : T⦄ (hts : t ≠ s) :
      ¬ UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (P t) (P s) (hP t).2.2.1 := by
    intro he
    exact hts ((hout t).symm.trans ((Quotient.sound he).trans (hout s)))
  let d (t : T) := Module.finrank ℂ (P t)
  let b (t : T) : OrthonormalBasis (Fin (d t)) ℂ (P t) := stdOrthonormalBasis ℂ (P t)
  let I (t : T) := {Q : A // classify Q = t}
  let F (a : Σ t, I t) : Submodule ℂ H := a.2.1.1
  have he (a : Σ t, I t) :
      UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (P a.1) (F a) (hP a.1).2.2.1 :=
    Quotient.exact ((hout a.1).trans a.2.2.symm)
  let U (a : Σ t, I t) : P a.1 ≃ₗᵢ[ℂ] F a := (he a).choose
  have hU (a : Σ t, I t) (k : K) (x : P a.1) :
      (U a ⟨ρ k x, (hP a.1).2.2.1 k x x.2⟩ : H) = ρ k (U a x) :=
    (he a).choose_spec k x
  have horth : Pairwise (fun a c => F a ⟂ F c) := by
    intro a c h
    exact ho a.2.1.2 c.2.1.2 (fun hc' => h ((Equiv.sigmaFiberEquiv classify).injective
      (Subtype.ext hc')))
  have hspan : (⨆ a, F a).topologicalClosure = ⊤ := by
    rw [← hs]
    congr 1
    apply le_antisymm
    · exact iSup_le fun a => le_sSup a.2.1.2
    · refine sSup_le fun V hV => ?_
      exact le_iSup F ⟨classify ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩⟩
  have hcard (t : T) : Finite (I t) ∧ (Nat.card (I t) : ℝ) ≤ C * d t :=
    compactFamily_natCard_le π K e hc hmult (hP t) (b t) (fun i => F ⟨t, i⟩)
      (fun i l hil => horth (fun he' => hil (eq_of_heq (Sigma.mk.inj_iff.mp he').2)))
      (fun i => U ⟨t, i⟩) (fun i => hU ⟨t, i⟩)
  let : ∀ t, Fintype (I t) := fun t => @Fintype.ofFinite _ (hcard t).1
  let J (a : Σ t, I t) := Fin (d a.1)
  let c (a : Σ t, I t) : OrthonormalBasis (J a) ℂ (F a) := (b a.1).map (U a)
  let B := hilbertBasisOfOrthogonalSubspaces F horth hspan c
  refine ⟨Sigma J, B, fun f s => ?_⟩
  let q (t : T) (i j : Fin (d t)) : ℝ := ‖⟪(b t i : H), Wf f (b t j : H)⟫_ℂ‖ ^ 2
  let L (a : Σ t, Fin (d t) × Fin (d t)) :=
    compactConjCoefficientL2 ρ hc (d a.1) (b a.1 a.2.1 : H) (b a.1 a.2.2 : H)
  have hL : Orthonormal ℂ L := orthonormal_compactConjCoefficientL2 ρ hc hρ P hP hne b
  have hB (a : Sigma J) : ‖Wf f (B a)‖ ^ 2 = ∑ i, q a.1.1 i a.2 := by
    rw [hilbertBasisOfOrthogonalSubspaces_apply]
    exact norm_sq_compactIntegration_copy π K e hσ (hP a.1.1).2.2.1
      (b a.1.1) (U a.1) (hU a.1) f a.2
  let D := s.image (fun a => a.1.1)
  let large : Finset (Sigma J) := (D.sigma (fun t => Finset.univ : ∀ t, Finset (I t))).sigma
    (fun _ => Finset.univ)
  have hsub : s ⊆ large := by
    intro a ha
    simp only [large, Finset.mem_sigma, Finset.mem_univ, and_true]
    exact Finset.mem_image_of_mem _ ha
  let w := compactContinuousToL2 f f.continuous
  have hpair (t : T) (i j : Fin (d t)) : (d t : ℝ) * q t i j = ‖⟪L ⟨t, i, j⟩, w⟫_ℂ‖ ^ 2 :=
    compactIntegration_coefficient_sq π K e hσ f (d t) (b t i : H) (b t j : H)
  have hcard' (t : T) : (Fintype.card (I t) : ℝ) ≤ max C 0 * d t := by
    rw [← Nat.card_eq_fintype_card]
    exact (hcard t).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  calc
    ∑ a ∈ s, ‖Wf f (B a)‖ ^ 2 ≤ ∑ a ∈ large, ‖Wf f (B a)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ t ∈ D, (Fintype.card (I t) : ℝ) * ∑ j, ∑ i, q t i j := by
      dsimp only [large]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      simp only [hB]
      change (∑ t ∈ D, ∑ _ : I t, ∑ j : Fin (d t), ∑ i, q t i j) = _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ t ∈ D, (max C 0 * d t) * ∑ j, ∑ i, q t i j := by
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcard' t)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = max C 0 * ∑ a ∈ D.sigma (fun _ => Finset.univ), ‖⟪L a, w⟫_ℂ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      simp only [mul_assoc, Finset.mul_sum, hpair, ← Finset.univ_product_univ,
        Finset.sum_product_right]
    _ ≤ _ := by
      rw [← norm_sq_compactContinuousToL2 f f.continuous]
      exact mul_le_mul_of_nonneg_left (hL.sum_inner_products_le w) (le_max_right _ _)

end Langlands.Archimedean
