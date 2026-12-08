import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionHolomorphy

/-!
# Admissibility of archimedean block inductions

If every block `π_i` has an admissible `(𝔤, K)`-module, then so does the block induction
`I(π, s)` for every `s`. A `K`-intertwiner `T : (ℂ^d, τ) → I(π, s)` is determined by the
values at the identity of its compact pictures. Their partial evaluations in block `i` are
`K_{n_i}`-intertwiners into `π_i`, so they lie in one finite-dimensional space, and the values
lie in one finite-dimensional space of functions on the Levi.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

/-! ### Functions with finite-dimensional partial evaluations -/

/-- A space of functions on a finite product, all of whose partial evaluations in each
coordinate `i` lie in a finite-dimensional space `E_i`, is finite-dimensional. -/
theorem finiteDimensional_of_partialEval_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} (E : ∀ i, Submodule ℂ (X i → ℂ)) [∀ i, FiniteDimensional ℂ (E i)]
    (V : Submodule ℂ ((∀ i, X i) → ℂ)) (hV : ∀ φ ∈ V, ∀ i m, partialEval i m φ ∈ E i) :
    FiniteDimensional ℂ V := by
  classical
  choose n p e he hep hexp using fun i => exists_evaluationCoordinates (E i)
  -- a function of some `E i` vanishing at the points `p i` vanishes
  have hzero : ∀ i, ∀ u ∈ E i, (∀ a, u (p i a) = 0) → u = 0 := by
    intro i u hu h
    rw [hexp i u hu]
    simp [h]
  let ev : V →ₗ[ℂ] ((∀ i, Fin (n i)) → ℂ) :=
    { toFun := fun φ b => (φ : (∀ i, X i) → ℂ) fun i => p i (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ev ?_
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  apply Subtype.ext
  funext m
  change (φ : (∀ i, X i) → ℂ) m = 0
  by_cases hne : ∀ i, Nonempty (Fin (n i))
  · let R (T : Finset ι) (m : ∀ i, X i) (b : ∀ i, Fin (n i)) : ∀ i, X i :=
      fun i => if i ∈ T then p i (b i) else m i
    have key : ∀ T : Finset ι, ∀ m, (∀ b, (φ : (∀ i, X i) → ℂ) (R T m b) = 0) →
        (φ : (∀ i, X i) → ℂ) m = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro m h
        obtain ⟨b⟩ : Nonempty (∀ i, Fin (n i)) := Pi.instNonempty
        simpa [R] using h b
      | insert j T hj ih =>
        intro m h
        refine ih m fun b => ?_
        have hu := hV φ φ.2 j (R T m b)
        have hu0 := hzero j _ hu fun a => by
          rw [partialEval_apply]
          have hR : Function.update (R T m b) j (p j a) = R (insert j T) m (Function.update b j a) := by
            funext i
            by_cases hij : i = j
            · subst hij
              simp [R]
            · simp only [R, Function.update_of_ne hij, Finset.mem_insert, hij, false_or]
          rw [hR]
          exact h _
        have := congrFun hu0 (m j)
        rw [partialEval_apply] at this
        have hR : Function.update (R T m b) j (m j) = R T m b := by
          funext i
          by_cases hij : i = j
          · subst hij
            simp [R, hj]
          · rw [Function.update_of_ne hij]
        rw [hR] at this
        exact this
    refine key Finset.univ m fun b => ?_
    have hR : R Finset.univ m b = fun i => p i (b i) := by
      funext i
      simp [R]
    rw [hR]
    exact congrFun hφ b
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hu := hzero i _ (hV φ φ.2 i m) fun a => isEmptyElim a
    have := congrFun hu (m i)
    rwa [partialEval_apply, Function.update_eq_self] at this

/-! ### The blocks of `K` -/

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The embedding `k ↦ L(1, …, k, …, 1)` of `K_{n_i}` into `K` through the `i`-th block. -/
def blockUnitary (i : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix.unitaryGroup (Fin N) F where
  toFun k := ⟨((B.leviEmbedding F (Function.update 1 i (Unitary.toUnits k)) :
      Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F),
    PrincipalSeries.leviEmbedding_mem_unitaryCompact _ (update_one_mem_unitaryCompact i k.2)⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    have h : Function.update (1 : B.Levi F) i (Unitary.toUnits (a * b)) =
        Function.update (1 : B.Levi F) i (Unitary.toUnits a) *
          Function.update (1 : B.Levi F) i (Unitary.toUnits b) := by
      rw [map_mul, ← Function.update_mul, mul_one]
    change ((B.leviEmbedding F (Function.update 1 i (Unitary.toUnits (a * b))) :
        Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      ((B.leviEmbedding F (Function.update 1 i (Unitary.toUnits a)) :
        Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *
      ((B.leviEmbedding F (Function.update 1 i (Unitary.toUnits b)) :
        Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)
    rw [h, map_mul, Units.val_mul]

/-- The block embedding of `K_{n_i}` into `K` is continuous. -/
theorem continuous_blockUnitary (i : Fin B.length) :
    Continuous (blockUnitary (F := F) (B := B) i) := by
  have hu : Continuous (Unitary.toUnits :
      Matrix.unitaryGroup (Fin (B.size i)) F → Langlands.GeneralLinear (B.size i) F) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  refine Continuous.subtype_mk ?_ _
  exact Units.continuous_val.comp ((B.leviEmbeddingContinuous F).continuous.comp
    (continuous_const.update i hu))

/-! ### Admissibility -/

/-- The compact picture of `T x` at `k` is the value at the identity of the compact picture of
`T (τ(k) x)`. -/
theorem compactRestriction_intertwiner_apply {π : Blocks F B} {s : Fin B.length → ℂ} {d : ℕ}
    {τ : Matrix.unitaryGroup (Fin N) F →* Matrix (Fin d) (Fin d) ℂ}
    {T : (Fin d → ℂ) →ₗ[ℂ] inducedKFinite π s} (hT : T ∈ gkIntertwiners (inducedRep π s) d τ)
    (x : Fin d → ℂ) (k : Matrix.unitaryGroup (Fin N) F) :
    compactRestriction (T (τ k *ᵥ x)) 1 = compactRestriction (T x) ⟨Unitary.toUnits k, k.2⟩ := by
  rw [hT k x]
  funext m
  rw [compactRestriction_inducedRep_apply, one_mul]

/-- **Admissibility of block inductions.** If every block `π_i` has an admissible
`(𝔤, K)`-module, then so does `I(π, s)` for every `s`. -/
theorem inducedAdmissibilityFor : InducedAdmissibilityFor F := by
  intro N B π hπ s d τ hτ
  classical
  -- the `K_{n_i}`-intertwiners into the blocks
  let τi : ∀ i, Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix (Fin d) (Fin d) ℂ :=
    fun i => τ.comp (blockUnitary i)
  let E : ∀ i, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) := fun i =>
    ⨆ j : Fin d, ((gkIntertwiners (π i).gkRep d (τi i)).map
      (LinearMap.applyₗ (Pi.single j 1))).map (π i).KFinite.subtype
  have hE : ∀ i, FiniteDimensional ℂ (E i) := fun i => by
    have hfin := hπ i d (τi i) (hτ.comp (continuous_blockUnitary i))
    have : ∀ j : Fin d, FiniteDimensional ℂ (((gkIntertwiners (π i).gkRep d (τi i)).map
        (LinearMap.applyₗ (Pi.single j 1))).map (π i).KFinite.subtype) :=
      fun j => Module.Finite.map _ _
    exact Submodule.finiteDimensional_iSup _
  have hmemE : ∀ i, ∀ A ∈ gkIntertwiners (π i).gkRep d (τi i), ∀ x : Fin d → ℂ,
      ((A x : (π i).KFinite) : Langlands.GeneralLinear (B.size i) F → ℂ) ∈ E i := by
    intro i A hA x
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin d → ℂ) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, Submodule.coe_smul]
    refine Submodule.smul_mem _ _ ?_
    refine (le_iSup (fun j : Fin d => ((gkIntertwiners (π i).gkRep d (τi i)).map
      (LinearMap.applyₗ (Pi.single j 1))).map (π i).KFinite.subtype) j) ?_
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hA)
  -- the functions on the Levi whose partial evaluations lie in the `E i`
  let V : Submodule ℂ (B.Levi F → ℂ) := ⨅ i, ⨅ m : B.Levi F, (E i).comap (partialEval i m)
  have hV : FiniteDimensional ℂ V := by
    refine finiteDimensional_of_partialEval_mem E V fun φ hφ i m => ?_
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap] at hφ
    exact hφ i m
  -- the value at the identity of the compact picture lies in `V`
  have hval : ∀ T ∈ gkIntertwiners (inducedRep π s) d τ, ∀ x : Fin d → ℂ,
      compactRestriction (T x) 1 ∈ V := by
    intro T hT x
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap]
    intro i m
    let A0 : (Fin d → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) :=
      partialEval i m ∘ₗ LinearMap.proj (1 : unitaryCompact F N) ∘ₗ
        (compactRestriction (π := π) (s := s)) ∘ₗ T
    have hA0 : ∀ y, A0 y ∈ (π i).KFinite := fun y => by
      obtain ⟨U, -, hUle, hU⟩ := exists_partialEval_compactRestriction_le (T y) i
      exact hUle (hU 1 m)
    let A : (Fin d → ℂ) →ₗ[ℂ] (π i).KFinite := LinearMap.codRestrict (π i).KFinite A0 hA0
    have hA : A ∈ gkIntertwiners (π i).gkRep d (τi i) := by
      intro k₁ y
      apply Subtype.ext
      change partialEval i m (compactRestriction (T (τ (blockUnitary i k₁) *ᵥ y)) 1) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
          (Unitary.toUnits k₁) (partialEval i m (compactRestriction (T y) 1))
      rw [compactRestriction_intertwiner_apply hT,
        rightTranslation_partialEval_compactRestriction (T y) i m 1 ⟨Unitary.toUnits k₁, k₁.2⟩]
      refine congrArg (fun k => partialEval i m (compactRestriction (T y) k)) ?_
      apply Subtype.ext
      apply Units.ext
      simp [blockUnitary]
    exact hmemE i A hA x
  -- the values at the identity determine the intertwiner
  let Ψ : gkIntertwiners (inducedRep π s) d τ →ₗ[ℂ] (Fin d → V) :=
    LinearMap.pi fun j => LinearMap.codRestrict V
      (LinearMap.proj (1 : unitaryCompact F N) ∘ₗ (compactRestriction (π := π) (s := s)) ∘ₗ
        LinearMap.applyₗ (Pi.single j 1) ∘ₗ (gkIntertwiners (inducedRep π s) d τ).subtype)
      (fun T => hval T.1 T.2 _)
  refine Module.Finite.of_injective Ψ fun T T' hTT' => ?_
  have hj : ∀ j, compactRestriction (T.1 (Pi.single j 1)) 1 =
      compactRestriction (T'.1 (Pi.single j 1)) 1 := fun j =>
    congrArg Subtype.val (congrFun hTT' j)
  have hx : ∀ x : Fin d → ℂ, x = ∑ j, x j • (Pi.single j 1 : Fin d → ℂ) := by
    intro x
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ x, compactRestriction (T.1 x) 1 = compactRestriction (T'.1 x) 1 := by
    intro x
    rw [hx x]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hj]
  apply Subtype.ext
  refine LinearMap.ext fun x => compactRestriction_injective s ?_
  funext k'
  let k : Matrix.unitaryGroup (Fin N) F := ⟨(k' : Langlands.GeneralLinear N F).val, k'.2⟩
  have hk : (⟨Unitary.toUnits k, k.2⟩ : unitaryCompact F N) = k' := by
    apply Subtype.ext
    apply Units.ext
    rfl
  rw [← hk, ← compactRestriction_intertwiner_apply T.2, ← compactRestriction_intertwiner_apply T'.2,
    h1]

/-- Admissibility of block inductions of admissible blocks over `ℝ` and over `ℂ`. -/
theorem inducedAdmissibility : InducedAdmissibility :=
  ⟨inducedAdmissibilityFor, inducedAdmissibilityFor⟩

end Langlands.NormalizedIntertwining.Archimedean
