import Langlands.Representation.NormalizedIntertwining.CocycleGammaSquareIntegrableScalar
import Langlands.Representation.NormalizedIntertwining.CocycleGammaRefinedScalar
import Langlands.Representation.NormalizedIntertwining.CocycleGammaBlockFactors
import Langlands.Representation.NormalizedIntertwining.CocycleGammaSegmentData
import Langlands.Representation.NormalizedIntertwining.CocycleGammaReductionData
import Langlands.Representation.NormalizedIntertwining.CocycleNaturality
import Langlands.Representation.Parabolic.NormalizedAdmissibilityProof

/-! # Reduction of the two-block gamma composition to square-integrable blocks -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Set _root_.Polynomial RankinSelberg

universe uF uV

section RationalFunctions

/-- If no denominator of a finite family of rational functions vanishes at `z`, then
neither does the denominator of the product, and evaluation at `z` is multiplicative. -/
theorem ratFunc_eval_prod {ι : Type*} (s : Finset ι) (f : ι → RationalFunctions) (z : ℂ)
    (h : ∀ i ∈ s, (f i).denom.eval z ≠ 0) :
    (∏ i ∈ s, f i).denom.eval z ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) z (∏ i ∈ s, f i) =
        ∏ i ∈ s, RatFunc.eval (RingHom.id ℂ) z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RatFunc.denom_one, RatFunc.eval_one]
  | insert a s ha ih =>
    have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨fun h0 => ?_, ?_⟩
    · have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) z
        (RatFunc.denom_mul_dvd (f a) (∏ i ∈ s, f i)) h0
      rw [Polynomial.eval₂_mul] at h1
      exact mul_ne_zero ha' h'.1 h1
    · rw [RatFunc.eval_mul (f := RingHom.id ℂ) (a := z) ha' h'.1, h'.2]

/-- Let `Γ₁ a b` and `Γ₂ b a` be rational functions whose denominators do not vanish at
`z₁`, respectively `z₂`. Then `(∏ Γ₂)(z₂) · (∏ Γ₁)(z₁)` is the quotient of the products of
the numerator values by the products of the denominator values. -/
theorem prod_prod_eval_mul_eq_div {α β : Type*} [Fintype α] [Fintype β]
    (Γ₁ : α → β → RationalFunctions) (Γ₂ : β → α → RationalFunctions) (z₁ z₂ : ℂ)
    (hne : ∏ a, ∏ b, (Γ₂ b a).denom.eval z₂ * (Γ₁ a b).denom.eval z₁ ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z₂ (∏ b, ∏ a, Γ₂ b a) *
        RatFunc.eval (RingHom.id ℂ) z₁ (∏ a, ∏ b, Γ₁ a b) =
      (∏ a, ∏ b, (Γ₂ b a).num.eval z₂ * (Γ₁ a b).num.eval z₁) /
        ∏ a, ∏ b, (Γ₂ b a).denom.eval z₂ * (Γ₁ a b).denom.eval z₁ := by
  have hd : ∀ a b, (Γ₂ b a).denom.eval z₂ ≠ 0 ∧ (Γ₁ a b).denom.eval z₁ ≠ 0 := fun a b =>
    mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp hne a (Finset.mem_univ _)) b (Finset.mem_univ _))
  have h₁ : RatFunc.eval (RingHom.id ℂ) z₁ (∏ a, ∏ b, Γ₁ a b) =
      ∏ a, ∏ b, RatFunc.eval (RingHom.id ℂ) z₁ (Γ₁ a b) := by
    rw [(ratFunc_eval_prod _ _ z₁ fun a _ =>
      (ratFunc_eval_prod _ _ z₁ fun b _ => (hd a b).2).1).2]
    exact Finset.prod_congr rfl fun a _ => (ratFunc_eval_prod _ _ z₁ fun b _ => (hd a b).2).2
  have h₂ : RatFunc.eval (RingHom.id ℂ) z₂ (∏ b, ∏ a, Γ₂ b a) =
      ∏ a, ∏ b, RatFunc.eval (RingHom.id ℂ) z₂ (Γ₂ b a) := by
    rw [(ratFunc_eval_prod _ _ z₂ fun b _ =>
      (ratFunc_eval_prod _ _ z₂ fun a _ => (hd a b).1).1).2, Finset.prod_comm]
    exact Finset.prod_congr rfl fun b _ => (ratFunc_eval_prod _ _ z₂ fun a _ => (hd a b).1).2
  rw [h₁, h₂, eq_div_iff hne, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  change ((Γ₂ b a).num.eval z₂ / (Γ₂ b a).denom.eval z₂ *
    ((Γ₁ a b).num.eval z₁ / (Γ₁ a b).denom.eval z₁)) * _ = _
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero (hd a b).1 (hd a b).2)]

end RationalFunctions

section Reindexing

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

/-- A product over the inversions of the refinement of `σ` is a product over the coarse
inversions `(i, j)` of `σ` and the pairs of refined blocks of `i` and `j`. -/
theorem prod_refinedInversions {M : Type*} [CommMonoid M]
    (f : Fin (B.flatten S).length × Fin (B.flatten S).length → M) :
    ∏ kl ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ), f kl =
      ∏ ij ∈ permutationInversions B.length σ, ∏ a : Fin (S ij.1).length,
        ∏ b : Fin (S ij.2).length,
          f (B.flattenBlockEquiv S ⟨ij.1, a⟩, B.flattenBlockEquiv S ⟨ij.2, b⟩) := by
  calc ∏ kl ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ), f kl
      = ∏ kl : ↥(permutationInversions (B.flatten S).length (refinedPermutation B S σ)),
          f kl.1 := (Finset.prod_coe_sort _ _).symm
    _ = ∏ x : (Σ ij : ↥(permutationInversions B.length σ),
          Fin (S ij.val.1).length × Fin (S ij.val.2).length),
          f (refinedInversionEquiv B S σ x).1 :=
        ((refinedInversionEquiv B S σ).prod_comp fun kl => f kl.1).symm
    _ = ∏ ij : ↥(permutationInversions B.length σ),
          ∏ ab : Fin (S ij.val.1).length × Fin (S ij.val.2).length,
            f (B.flattenBlockEquiv S ⟨ij.val.1, ab.1⟩,
              B.flattenBlockEquiv S ⟨ij.val.2, ab.2⟩) := by
        rw [Fintype.prod_sigma]
        rfl
    _ = ∏ ij : ↥(permutationInversions B.length σ), ∏ a : Fin (S ij.val.1).length,
          ∏ b : Fin (S ij.val.2).length,
            f (B.flattenBlockEquiv S ⟨ij.val.1, a⟩, B.flattenBlockEquiv S ⟨ij.val.2, b⟩) :=
        Finset.prod_congr rfl fun ij _ => Fintype.prod_prod_type _
    _ = _ := Finset.prod_coe_sort (permutationInversions B.length σ) fun ij =>
          ∏ a : Fin (S ij.1).length, ∏ b : Fin (S ij.2).length,
            f (B.flattenBlockEquiv S ⟨ij.1, a⟩, B.flattenBlockEquiv S ⟨ij.2, b⟩)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The `inversionPairRegular` product of the refinement of `σ`, for polynomials indexed
by refined blocks and evaluated at the refinement of `s` with zero inner exponents, is the
product over the coarse inversions `(i, j)` of `σ` and the pairs of refined blocks `a` of
`i` and `b` of `j` of `P_{jb, ia}(q^{-(s_j - s_i)}) P_{ia, jb}(q^{-(s_i - s_j)})`. -/
theorem regularEval_inversionPairRegular_refined
    (P : (Σ i, Fin (S i).length) → (Σ i, Fin (S i).length) → ℂ[X]) (s : Fin B.length → ℂ) :
    regularEval T (inversionPairRegular T (refinedPermutation B S σ) fun k l =>
        P ((B.flattenBlockEquiv S).symm k) ((B.flattenBlockEquiv S).symm l))
        (refinedParameter B S 0 s) =
      ∏ ij ∈ permutationInversions B.length σ, ∏ a : Fin (S ij.1).length,
        ∏ b : Fin (S ij.2).length,
          (P ⟨ij.2, b⟩ ⟨ij.1, a⟩).eval (spectralPoint T.residueCardinality (s ij.2 - s ij.1)) *
            (P ⟨ij.1, a⟩ ⟨ij.2, b⟩).eval
              (spectralPoint T.residueCardinality (s ij.1 - s ij.2)) := by
  rw [regularEval_inversionPairRegular, prod_refinedInversions]
  simp only [refinedParameter, Equiv.symm_apply_apply, Pi.zero_apply, Complex.ofReal_zero,
    add_zero]

end Reindexing

section BlockGamma

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

/-- A block pair gamma factor is unique. -/
theorem isBlockPairGammaFactor_unique
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n t : ℕ}
    {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {G G' : RationalFunctions}
    (h : IsBlockPairGammaFactor.{uF, uV} F ψ ν A D G)
    (h' : IsBlockPairGammaFactor.{uF, uV} F ψ ν A D G') : G = G' := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact h.unique h'

/-- The form of `exists_blockPairGammaFactors` for representations of positive ranks
whose gamma factor is given as a block pair gamma factor. -/
theorem exists_blockPairGammaFactors_of_pos
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t)
    {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    (hD : D.IsAdmissible)
    (d dv : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} n)
    (e ev : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} t)
    (a : Fin d.shape.length ≃ Fin dv.shape.length)
    (b : Fin e.shape.length ≃ Fin ev.shape.length)
    (hd : d.IsLanglandsQuotient A) (hdv : dv.IsLanglandsQuotient A.contragredient)
    (he : e.IsLanglandsQuotient D) (hev : ev.IsLanglandsQuotient D.contragredient)
    (ha : ∀ j, Classification.RankIso (d.blocks j).contragredient (dv.blocks (a j)))
    (hb : ∀ k, Classification.RankIso (e.blocks k).contragredient (ev.blocks (b k)))
    {G : RationalFunctions} (hG : IsBlockPairGammaFactor.{uF, uV} F ψ ν A D.contragredient G) :
    ∃ g : Fin d.shape.length → Fin e.shape.length → RationalFunctions,
      (∀ j k, IsBlockPairGammaFactor.{uF, uV} F ψ ν (d.blocks j) (e.blocks k).contragredient
        (g j k)) ∧ G = ∏ j, ∏ k, g j k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  exact exists_blockPairGammaFactors ψ ν hD d dv e ev a b hd hdv he hev ha hb hG

end BlockGamma

section Presentation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Let each admissible block `Π_i` be the normalized induction of irreducible admissible
refined blocks `δ_{i,j}[v_{i,j}]`. Then the unnormalized intertwining operator of `σ` on
`W` has a self-dual rational presentation: pull back a presentation of the refined
operator. -/
theorem exists_selfDualPresentation_of_refinement {N : ℕ} (B : BlockShape N)
    (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (W : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (e : letI := F.canonicalTopologicalData.topology
      ∀ i, W i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i))
    (hW : letI := F.canonicalTopologicalData.topology; ∀ i, (W i).IsAdmissible)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible) :
    ∃ P : RationalFamily W (permutedBlocks σ W) id (permutedParameter σ),
      IsSelfDualUnnormalizedPresentation F ψ ν σ W P := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let μ : MeasureTheory.Measure F.Carrier := ν.val.measure
  let : μ.IsAddHaarMeasure := ν.val.isAddHaar
  obtain ⟨P', hP'⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν _ (B.flatten S)
    (Parabolic.flattenedSmoothFamily F T B S δ) (fun k => hδ _ _) (refinedPermutation B S σ)
  have hreg := exists_regular_refinedParameter_of_unnormalized T B S σ δ v P' (μ := μ) hP'
  exact ⟨refinementPullback T B S σ W δ v e P' hreg,
    isUnnormalizedPresentation_refinementPullback T B S σ W δ v e P' hreg (μ := μ) hP' hW⟩

end Presentation

section Main

/-- The only inversion of the transposition of two blocks. -/
theorem permutationInversions_swap_zero_one :
    permutationInversions 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) =
      {((0 : Fin 2), (1 : Fin 2))} := by
  decide

set_option maxHeartbeats 8000000 in
/-- **Reduction to essentially square-integrable blocks.** The two-block gamma
composition for irreducible admissible blocks follows from its case of irreducible,
admissible, essentially square-integrable blocks. -/
theorem twoBlockGammaCompositionReduction :
    TwoBlockGammaCompositionReductionStatement.{uF, uV} := by
  intro hsi p _ F ψ ν m n hm hn π hπ M₁ M₂ hM₁ hM₂ G₁ G₂ hG₁ hG₂
  let T := F.canonicalTopologicalData
  let := T.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => T.generalLinearTopologicalGroup k
  let B := Shahidi.twoBlocks m n hm hn
  let σ : Equiv.Perm (Fin B.length) := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  have hσ : σ * σ = 1 := Equiv.swap_mul_self _ _
  -- Square-integrable data of the blocks and of their contragredients.
  choose d dv a hd hdv ha using fun i : Fin B.length =>
    exists_squareIntegrableData_contragredient F T (B.positive i) (π i) (hπ i).1
  let S : BlockRefinement B := fun i => (d i).shape
  let δ : ∀ i, Blocks.{uF, max uF uV} T (S i) := fun i => (d i).blocks
  let W : Blocks.{uF, max uF uV} T B := standardBlocks F d
  let E := standardBlocksRefinementIso F d
  obtain ⟨f, hf⟩ := exists_surjective_standardBlocks F π d hd
  have hδ : ∀ i j, Representation.IsIrreducible (δ i j).representation ∧
      (δ i j).IsAdmissible :=
    fun i j => ⟨(d i).irreducible j, ((d i).essentiallySquareIntegrable j).isAdmissible⟩
  have hW : ∀ i, (W i).IsAdmissible := fun i =>
    Parabolic.normalizedInductionAdmissibility F T (d i).shape _
      ((d i).shape.blockTensor fun j => ((d i).blocks j).representation)
      (FiniteTensor.isAdmissible_external _ fun j =>
        ((d i).essentiallySquareIntegrable j).isAdmissible)
  -- Self-dual presentations of the operators on the standard modules.
  obtain ⟨N₁, hN₁⟩ := exists_selfDualPresentation_of_refinement ψ ν B S σ W δ 0 E hW hδ
  obtain ⟨N₂, hN₂⟩ := exists_selfDualPresentation_of_refinement ψ ν (permutedShape B σ)
    (permutedRefinement B S σ) σ (permutedBlocks σ W) (fun i => δ (σ⁻¹ i)) 0
    (fun i => E (σ⁻¹ i)) (fun i => hW (σ⁻¹ i)) (fun i j => hδ (σ⁻¹ i) j)
  -- Block gamma factors of the refined blocks.
  let bE := B.flattenBlockEquiv S
  choose Γ' hΓ' using fun q q' : (Σ i, Fin (S i).length) =>
    exists_isBlockPairGammaFactor_contragredient F ψ ν ((S q.1).positive q.2)
      ((S q'.1).positive q'.2) (δ q.1 q.2) (δ q'.1 q'.2) (hδ _ _) (hδ _ _)
  let Γ : Fin (B.flatten S).length → Fin (B.flatten S).length → RationalFunctions :=
    fun k l => Γ' (bE.symm k) (bE.symm l)
  let τ := refinedPermutation B S σ
  let aR := inversionPairRegular T τ fun k l => (Γ' (bE.symm k) (bE.symm l)).denom
  let bR := inversionPairRegular T τ fun k l => (Γ' (bE.symm k) (bE.symm l)).num
  have hflat : ∀ k,
      Representation.IsIrreducible (Parabolic.flattenedSmoothFamily F T B S δ k).representation ∧
        (Parabolic.flattenedSmoothFamily F T B S δ k).IsAdmissible ∧
        T.IsEssentiallySquareIntegrable
          (Parabolic.flattenedSmoothFamily F T B S δ k).representation :=
    fun k => ⟨(d (bE.symm k).1).irreducible (bE.symm k).2,
      ((d (bE.symm k).1).essentiallySquareIntegrable (bE.symm k).2).isAdmissible,
      (d (bE.symm k).1).essentiallySquareIntegrable (bE.symm k).2⟩
  have hinvne : ∀ kl ∈ permutationInversions (B.flatten S).length τ,
      (bE.symm kl.1).1 ≠ (bE.symm kl.2).1 := by
    intro kl hkl
    have h' : (bE (bE.symm kl.1), bE (bE.symm kl.2)) ∈
        permutationInversions (B.flatten S).length τ := by
      simpa only [Equiv.apply_symm_apply] using hkl
    exact ((mem_permutationInversions_iff (n := B.length) σ _).mp
      ((mem_refinedPermutationInversions_iff B S σ _ _).mp h')).1.ne
  have hx : ∀ s, refinedParameter B S 0 s = fun k => s (bE.symm k).1 := by
    intro s
    funext k
    change s _ + ((0 : ∀ i, Fin (S i).length → ℝ) _ _ : ℂ) = _
    rw [Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero, add_zero]
  have ha0 : ∃ s, regularEval T aR (refinedParameter B S 0 s) ≠ 0 := by
    obtain ⟨s, hs⟩ := (isOpen_dense_prod_pair_ne_zero T (fun k => (bE.symm k).1) _ hinvne
      (fun k l => (Γ k l).denom)
      fun _ _ => ⟨RatFunc.denom_ne_zero _, RatFunc.denom_ne_zero _⟩).2.nonempty
    refine ⟨s, ?_⟩
    rw [hx, regularEval_inversionPairRegular]
    exact hs
  -- The scalar relation on the standard modules, from the refined relation.
  obtain ⟨U₀, hU₀o, hU₀d, hU₀⟩ := exists_dense_smul_comp_eq_of_refined (ψ := ψ) (ν := ν)
    (B := B) (S := S) (v := 0) (σ := σ) unnormalizedPresentationExistence_proof.{uF, uV}
    σ hσ W δ E hW (fun k => hδ _ _) aR bR
    (fun P Q hP hQ x hx₁ hx₂ => smul_comp_eq_of_squareIntegrable hsi hflat Γ
      (fun k l _ => hΓ' (bE.symm k) (bE.symm l)) (refinedOppositePermutation_mul B S σ σ hσ)
      P Q hP hQ x hx₁ hx₂) ha0
  have hreg₁ := isOpen_dense_regular N₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hreg₂ := isOpen_dense_regular N₂ (permutedParameter (B := B) σ)
    (permutedParameterCLM σ) (fun _ => rfl) (permutedParameter_surjective σ)
  have hU := isOpen_dense_inter (isOpen_dense_inter ⟨hU₀o, hU₀d⟩ hreg₁) hreg₂
  -- The gamma factors of the pairs as products of refined block gamma factors.
  obtain ⟨g₁, hg₁, hG₁e⟩ := exists_blockPairGammaFactors_of_pos ψ ν (B.positive (0 : Fin 2))
    (B.positive (1 : Fin 2)) (hπ (1 : Fin 2)).2 (d (0 : Fin 2)) (dv (0 : Fin 2))
    (d (1 : Fin 2)) (dv (1 : Fin 2)) (a (0 : Fin 2)) (a (1 : Fin 2)) (hd (0 : Fin 2))
    (hdv (0 : Fin 2)) (hd (1 : Fin 2)) (hdv (1 : Fin 2)) (ha (0 : Fin 2)) (ha (1 : Fin 2)) hG₁
  obtain ⟨g₂, hg₂, hG₂e⟩ := exists_blockPairGammaFactors_of_pos ψ ν (B.positive (1 : Fin 2))
    (B.positive (0 : Fin 2)) (hπ (0 : Fin 2)).2 (d (1 : Fin 2)) (dv (1 : Fin 2))
    (d (0 : Fin 2)) (dv (0 : Fin 2)) (a (1 : Fin 2)) (a (0 : Fin 2)) (hd (1 : Fin 2))
    (hdv (1 : Fin 2)) (hd (0 : Fin 2)) (hdv (0 : Fin 2)) (ha (1 : Fin 2)) (ha (0 : Fin 2)) hG₂
  have hG₁' : G₁ = ∏ a, ∏ b, Γ' ⟨(0 : Fin 2), a⟩ ⟨(1 : Fin 2), b⟩ :=
    hG₁e.trans (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ =>
      isBlockPairGammaFactor_unique (hg₁ j k) (hΓ' ⟨(0 : Fin 2), j⟩ ⟨(1 : Fin 2), k⟩))
  have hG₂' : G₂ = ∏ b, ∏ a, Γ' ⟨(1 : Fin 2), b⟩ ⟨(0 : Fin 2), a⟩ :=
    hG₂e.trans (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ =>
      isBlockPairGammaFactor_unique (hg₂ j k) (hΓ' ⟨(1 : Fin 2), j⟩ ⟨(0 : Fin 2), k⟩))
  have hinv : permutationInversions B.length σ = {((0 : Fin 2), (1 : Fin 2))} :=
    permutationInversions_swap_zero_one
  refine ⟨_, hU.1, hU.2.nonempty, ?_⟩
  rintro s ⟨⟨hs₀, hs₁⟩, hs₂⟩ hm₁ hm₂
  obtain ⟨hane, hcomp⟩ := hU₀ s hs₀
  have hc := hcomp N₁ N₂ hN₁ hN₂ hs₁ hs₂
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hc' := unnormalizedScalar_of_quotient f ν.val.measure σ hσ N₁ M₁ N₂ M₂ s _ hf hN₁ hM₁
    hN₂ hM₂ hs₁ hm₁ hs₂ hm₂ hc
  have hRa := regularEval_inversionPairRegular_refined B S σ T
    (fun q q' => (Γ' q q').denom) s
  have hRb := regularEval_inversionPairRegular_refined B S σ T
    (fun q q' => (Γ' q q').num) s
  rw [hinv, Finset.prod_singleton] at hRa hRb
  have hscalar : RatFunc.eval (RingHom.id ℂ)
        (spectralPoint F.canonicalTopologicalData.residueCardinality
          (s (1 : Fin 2) - s (0 : Fin 2))) G₂ *
      RatFunc.eval (RingHom.id ℂ)
        (spectralPoint F.canonicalTopologicalData.residueCardinality
          (s (0 : Fin 2) - s (1 : Fin 2))) G₁ =
      regularEval T bR (refinedParameter B S 0 s) /
        regularEval T aR (refinedParameter B S 0 s) := by
    rw [hRa, hRb, hG₁', hG₂']
    rw [hRa] at hane
    exact prod_prod_eval_mul_eq_div (fun a b => Γ' ⟨(0 : Fin 2), a⟩ ⟨(1 : Fin 2), b⟩)
      (fun b a => Γ' ⟨(1 : Fin 2), b⟩ ⟨(0 : Fin 2), a⟩) _ _ hane
  rw [← hscalar] at hc'
  exact hc'

end Main

end Langlands.NormalizedIntertwining
