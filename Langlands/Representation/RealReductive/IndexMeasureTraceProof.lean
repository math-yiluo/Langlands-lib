import Langlands.Representation.RealReductive.IndexMeasureTraceStatement
import Langlands.Representation.RealReductive.DolbeaultCochainIntertwiners
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Analysis.CompactCharacterTrace
import Langlands.Representation.RealReductive.PairCompatibleProof

/-!
# The trace of the index measure: proof

This file proves `IndexMeasureTraceStatement`. For each degree `q`, the Dolbeault cochains
`C^q(V; E)` are the `K`-intertwiners `Λ^q 𝔭⁻ ⊗ E → V_K`
(`HermitianGrading.dolbeaultCochainsEquiv`), and these are the intertwiners from the matrix
representation `τ_q` of `K` on `Λ^q 𝔭⁻ ⊗ E` into `V`, since the image of an intertwiner consists
of `K`-finite vectors, which lie in `V_K` for admissible `V` (`intertwinersMatrixEquiv`). The
character integral `∫_K tr τ_q(k⁻¹) π(k) dk` is then trace class with trace `dim C^q(V; E)`
(`Analysis.compactCharacterTrace`), and the index measure `φ_E dk` is the alternating sum of
these character integrals (`hasTraceOn_of_finset_sum`).
-/

noncomputable section

open Langlands.Archimedean MeasureTheory Langlands.Analysis.OperatorIdeals Matrix

open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

section MatrixIntertwiners

variable {K : Type*} [Group K] {W : Type*} [AddCommMonoid W] [Module ℂ W]

/-- The matrix representation `k ↦ [τ(k)]_B` of a representation `τ` in a basis `B`. -/
def matrixRep {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℂ W)
    (τ : Representation ℂ K W) : K →* Matrix ι ι ℂ where
  toFun k := LinearMap.toMatrix B B (τ k)
  map_one' := by rw [map_one]; exact LinearMap.toMatrix_one B
  map_mul' k k' := by rw [map_mul]; exact LinearMap.toMatrix_mul B (τ k) (τ k')

theorem matrixRep_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℂ W)
    (τ : Representation ℂ K W) (k : K) :
    matrixRep B τ k = LinearMap.toMatrix B B (τ k) := rfl

/-- In coordinates, `[τ(k)]_B y` is the coordinate vector of `τ(k)` applied to the vector with
coordinates `y`. -/
theorem matrixRep_mulVec {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (τ : Representation ℂ K W)
    (k : K) (y : Fin d → ℂ) :
    matrixRep B τ k *ᵥ y = B.equivFun (τ k (B.equivFun.symm y)) := by
  have h := LinearMap.toMatrix_mulVec_repr B B (τ k) (B.equivFun.symm y)
  have hy : ⇑(B.repr (B.equivFun.symm y)) = y := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hy] at h
  rw [matrixRep_apply, h, Module.Basis.equivFun_apply]

theorem trace_matrixRep [Module.Free ℂ W] [Module.Finite ℂ W] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ W) (τ : Representation ℂ K W) (k : K) :
    (matrixRep B τ k).trace = LinearMap.trace ℂ W (τ k) :=
  (LinearMap.trace_eq_matrix_trace ℂ B (τ k)).symm

variable [TopologicalSpace K] {H : Type*} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- **Intertwiners into a space containing the `K`-finite vectors.** Let `π` be a
representation of `K` on `H`, and `ι : V_K → H` an injective linear map whose image contains
every vector whose `K`-translates span a finite-dimensional space, intertwining a representation
`ρ` of `K` on `V_K` with `π`. For a representation `τ` of `K` on `W` with basis `B`, a submodule
`S` of `Hom(W, V_K)` that consists of the `K`-intertwiners from `τ` to `ρ` is isomorphic to the
space of intertwiners from the matrix representation `[τ]_B` into `π`, by `f ↦ ι ∘ f ∘ B`. -/
def intertwinersMatrixEquiv (π : K →* (H →L[ℂ] H)) {VK : Type*} [AddCommGroup VK]
    [Module ℂ VK] (ι : VK →ₗ[ℂ] H) (hι : Function.Injective ι) (ρ : Representation ℂ K VK)
    (hρ : ∀ (k : K) (x : VK), ι (ρ k x) = π k (ι x))
    (hfin : ∀ v : H, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π k v)) →
      v ∈ LinearMap.range ι)
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (τ : Representation ℂ K W)
    (S : Submodule ℂ (W →ₗ[ℂ] VK)) (hS : ∀ f, f ∈ S ↔ ∀ k : K, f ∘ₗ τ k = ρ k ∘ₗ f) :
    S ≃ₗ[ℂ] Analysis.intertwinersOf π d (matrixRep B τ) := by
  let Φ : S →ₗ[ℂ] Analysis.intertwinersOf π d (matrixRep B τ) :=
    { toFun := fun f => ⟨ι ∘ₗ (f : W →ₗ[ℂ] VK) ∘ₗ B.equivFun.symm.toLinearMap, by
        intro k y
        have hk := LinearMap.congr_fun ((hS f).1 f.2 k) (B.equivFun.symm y)
        simp only [LinearMap.comp_apply] at hk
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [matrixRep_mulVec, LinearEquiv.symm_apply_apply, hk, hρ]⟩
      map_add' := fun f g => Subtype.ext (LinearMap.ext fun y => by simp)
      map_smul' := fun a f => Subtype.ext (LinearMap.ext fun y => by simp) }
  refine LinearEquiv.ofBijective Φ ⟨fun f g hfg => ?_, fun T => ?_⟩
  · refine Subtype.ext (LinearMap.ext fun w => hι ?_)
    have h := LinearMap.congr_fun (congrArg Subtype.val hfg) (B.equivFun w)
    simpa [Φ] using h
  · have hmem : ∀ y, (T : (Fin d → ℂ) →ₗ[ℂ] H) y ∈ LinearMap.range ι := fun y => hfin _ (by
      refine Submodule.finiteDimensional_of_le
        (S₂ := LinearMap.range (T : (Fin d → ℂ) →ₗ[ℂ] H)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨matrixRep B τ k *ᵥ y, T.2 k y⟩)
    let f₀ : W →ₗ[ℂ] VK := (LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ
      ((T : (Fin d → ℂ) →ₗ[ℂ] H) ∘ₗ B.equivFun.toLinearMap).codRestrict _ fun w => hmem _
    have hιf₀ : ∀ w, ι (f₀ w) = (T : (Fin d → ℂ) →ₗ[ℂ] H) (B.equivFun w) := fun w => by
      have h := LinearEquiv.ofInjective_apply ι (h := hι)
        ((LinearEquiv.ofInjective ι hι).symm
          (((T : (Fin d → ℂ) →ₗ[ℂ] H) ∘ₗ B.equivFun.toLinearMap).codRestrict _
            (fun w => hmem _) w))
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    have hf₀ : f₀ ∈ S := (hS f₀).2 fun k => LinearMap.ext fun w => hι (by
      change ι (f₀ (τ k w)) = ι (ρ k (f₀ w))
      rw [hρ, hιf₀, hιf₀, ← T.2 k, matrixRep_mulVec, LinearEquiv.symm_apply_apply])
    refine ⟨⟨f₀, hf₀⟩, Subtype.ext (LinearMap.ext fun y => ?_)⟩
    change ι (f₀ (B.equivFun.symm y)) = _
    rw [hιf₀, LinearEquiv.apply_symm_apply]

end MatrixIntertwiners

section CharacterIntegral

/-- **The character integral of a `K`-type.** Let `K` be a compact group with Haar probability
measure `μ`, `π` a jointly continuous representation of `K` on a Hilbert space `H` all of whose
spaces of matrix intertwiners are finite-dimensional, and `V_K ⊆ H` a subspace containing the
`K`-finite vectors, on which `K` acts by `ρ`. Let `τ` be a representation of `K` on a
finite-dimensional space `W` with continuous coefficients, and `S` the space of
`K`-intertwiners `W → V_K`. Then `S` is finite-dimensional and `∫_K tr τ(k⁻¹) π(k) dk` is
trace class with trace `dim S`. -/
theorem exists_characterIntegral_of_intertwiners {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : K →* (H →L[ℂ] H)) (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hadm : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (Analysis.intertwinersOf π d τ))
    {VK : Type*} [AddCommGroup VK] [Module ℂ VK] (ι : VK →ₗ[ℂ] H) (hι : Function.Injective ι)
    (ρ : Representation ℂ K VK) (hρ : ∀ (k : K) (x : VK), ι (ρ k x) = π k (ι x))
    (hfin : ∀ v : H, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π k v)) →
      v ∈ LinearMap.range ι)
    {W : Type*} [AddCommMonoid W] [Module ℂ W] [Module.Free ℂ W] [Module.Finite ℂ W]
    (τ : Representation ℂ K W) (hτ : ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k w))
    (S : Submodule ℂ (W →ₗ[ℂ] VK)) (hS : ∀ f, f ∈ S ↔ ∀ k : K, f ∘ₗ τ k = ρ k ∘ₗ f) :
    Module.Finite ℂ S ∧ ∃ T : H →L[ℂ] H, IsTraceClass T ∧
      operatorTrace T = (Module.finrank ℂ S : ℂ) ∧
      ∀ x : H, Integrable (fun k : K => LinearMap.trace ℂ W (τ k⁻¹) • π k x) μ ∧
        T x = ∫ k, LinearMap.trace ℂ W (τ k⁻¹) • π k x ∂μ := by
  let B := Module.finBasis ℂ W
  have hτm : Continuous (matrixRep B τ) :=
    continuous_pi fun i => continuous_pi fun j => by
      simpa [matrixRep_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
        hτ (B j) (B.coord i)
  have hfd := hadm _ (matrixRep B τ) hτm
  let e := intertwinersMatrixEquiv π ι hι ρ hρ hfin B τ S hS
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := Analysis.compactCharacterTrace K μ H π hπ _ (matrixRep B τ) hτm hfd
  refine ⟨T, hT1, by rw [hT2, e.finrank_eq], ?_⟩
  have htr : ∀ k : K, (matrixRep B τ k⁻¹).trace = LinearMap.trace ℂ W (τ k⁻¹) :=
    fun k => trace_matrixRep B τ k⁻¹
  simpa only [htr] using hT3

end CharacterIntegral

section TraceSum

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Alternating sums of integrated operators.** If `f = ∑_i a_i g_i` on `H` and each `g_i`
integrates `π` on `H` to a trace-class operator of trace `t_i`, then `f` integrates `π` on `H`
to a trace-class operator of trace `∑_i a_i t_i`. -/
theorem hasTraceOn_of_finset_sum (π : G →* (V →L[ℂ] V)) (H : Subgroup G) [MeasurableSpace H]
    [BorelSpace H] (μ : Measure H) (f : G → ℂ) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (g : ι → H → ℂ) (hf : ∀ h : H, f h = ∑ i ∈ s, a i * g i h) (t : ι → ℂ)
    (hg : ∀ i ∈ s, ∃ T : V →L[ℂ] V, IsTraceClass T ∧ operatorTrace T = t i ∧
      ∀ x : V, Integrable (fun h : H => g i h • π h x) μ ∧
        T x = ∫ h, g i h • π h x ∂μ) :
    HasTraceOn π H μ f (∑ i ∈ s, a i * t i) := by
  classical
  choose! T hT using hg
  have hsum : ∀ s' ⊆ s, IsTraceClass (∑ i ∈ s', a i • T i) ∧
      operatorTrace (∑ i ∈ s', a i • T i) = ∑ i ∈ s', a i * t i := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; simp [isTraceClass_zero, operatorTrace_zero]
    | insert b s' hb ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert b s').trans hs)
      have hbs : b ∈ s := hs (Finset.mem_insert_self b s')
      have hb' : IsTraceClass (a b • T b) := isTraceClass_smul _ _ (hT b hbs).1
      rw [Finset.sum_insert hb, Finset.sum_insert hb]
      refine ⟨isTraceClass_add _ _ hb' h1, ?_⟩
      rw [operatorTrace_add _ _ hb' h1, h2, operatorTrace_smul _ _ (hT b hbs).1, (hT b hbs).2.1]
  obtain ⟨h1, h2⟩ := hsum s subset_rfl
  refine ⟨∑ i ∈ s, a i • T i, h1, h2, fun x => ?_⟩
  have hint : (fun h : H => f h • π h x) =
      fun h => ∑ i ∈ s, a i • (g i h • π h x) := by
    funext h
    rw [hf h, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  have hi : ∀ i ∈ s, Integrable (fun h : H => a i • (g i h • π h x)) μ :=
    fun i hi => ((hT i hi).2.2 x).1.smul (a i)
  rw [hint]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul, _root_.smul_apply, ((hT i hi).2.2 x).2]

end TraceSum

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trace of the index measure** (Labesse 1991, §2, p. 609, in Dolbeault form). -/
theorem indexMeasureTrace (R : RealReductiveGroup 𝔸 G) :
    IndexMeasureTraceStatement.{u, v, w, w₂} R := by
  intro Hg E _ _ _ σK σ hσK V hadm ρ dπ hHC
  have hP := R.harishChandraPair_isCompatible
  have hρd : ∀ (γ : ℝ → R.maximalCompact) (X : R.complexLieAlgebra),
      R.harishChandraPair.IsTangent γ X → ∀ (v : harishChandraSpace R V.toFrechet)
        (ℓ : harishChandraSpace R V.toFrechet →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (dπ X v)) 0 := hHC.2.2.2.2.1
  have hσd : ∀ (γ : ℝ → R.maximalCompact) (X : R.harishChandraPair.kAlgebra),
      R.harishChandraPair.IsTangent γ (X : R.complexLieAlgebra) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0 := hσK.2
  let j : harishChandraSpace R V.toFrechet →ₗ[ℂ] V.Space := (harishChandraSpace R V.toFrechet).subtype
  have hj : Function.Injective j := Subtype.val_injective
  have hK : ∀ w : V.toFrechet.Space,
      w ∈ kFiniteVectors V.toFrechet.linearRepresentation R.maximalCompact →
        w ∈ harishChandraSpace R V.toFrechet := fun w hw => by
    rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm]
    exact hw
  have hfin : ∀ v : V.Space, FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : R.maximalCompact => (V.action.comp R.maximalCompact.subtype) k v)) →
      v ∈ LinearMap.range j := fun v hv => ⟨⟨v, hK v hv⟩, rfl⟩
  have hρj : ∀ (k : R.maximalCompact) (x : harishChandraSpace R V.toFrechet),
      j (ρ k x) = (V.action.comp R.maximalCompact.subtype) k (j x) := fun k x => hHC.1 k x
  have hcont : Continuous fun p : R.maximalCompact × V.Space =>
      (V.action.comp R.maximalCompact.subtype) p.1 p.2 :=
    V.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hadm' : ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ
        (Analysis.intertwinersOf (V.action.comp R.maximalCompact.subtype) d τ) := by
    intro d τ hτ
    obtain ⟨q, hq, hqe⟩ : ∃ q : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V.Space), FiniteDimensional ℂ q ∧
        ∀ T, T ∈ q ↔ T ∈ Analysis.intertwinersOf (V.action.comp R.maximalCompact.subtype) d τ :=
      ⟨_, hadm d τ hτ, fun T => Iff.rfl⟩
    exact Submodule.finiteDimensional_of_le (fun T hT => (hqe T).2 hT)
  have hmain : ∀ q : ℕ, Module.Finite ℂ (Hg.indexIntertwiners ρ σK q) ∧
      ∃ T : V.Space →L[ℂ] V.Space, IsTraceClass T ∧
        operatorTrace T = (Module.finrank ℂ (Hg.indexIntertwiners ρ σK q) : ℂ) ∧
        ∀ x : V.Space, Integrable (fun k : R.maximalCompact =>
          LinearMap.trace ℂ (⋀[ℂ]^q Hg.minus ⊗[ℂ] E) (Hg.indexRep σK q k⁻¹) •
            (V.action.comp R.maximalCompact.subtype) k x) R.maximalCompactHaar ∧
          T x = ∫ k, LinearMap.trace ℂ (⋀[ℂ]^q Hg.minus ⊗[ℂ] E) (Hg.indexRep σK q k⁻¹) •
            (V.action.comp R.maximalCompact.subtype) k x ∂R.maximalCompactHaar := fun q =>
    exists_characterIntegral_of_intertwiners R.maximalCompactHaar _ hcont hadm' j hj ρ hρj hfin
      (Hg.indexRep σK q) (continuous_indexRep_coefficient R Hg σK hσK.1 q) _
      (Hg.mem_indexIntertwiners_iff ρ σK q)
  refine ⟨fun q => ?_, ?_⟩
  · have := (hmain q).1
    exact Module.Finite.equiv (Hg.dolbeaultCochainsEquiv hP ρ dπ σK σ hρd hσd q).symm
  · have hidx : (Hg.dolbeaultIndex ρ dπ σK σ : ℂ) =
        ∑ q ∈ Finset.range (Module.finrank ℂ Hg.minus + 1),
          (-1 : ℂ) ^ q * (Module.finrank ℂ (Hg.dolbeaultCochains ρ dπ σK σ q) : ℂ) := by
      simp [HermitianGrading.dolbeaultIndex]
    rw [hidx]
    refine hasTraceOn_of_finset_sum V.action R.maximalCompact R.maximalCompactHaar _ _ _
      (fun q k => LinearMap.trace ℂ _ (Hg.indexRep σK q k⁻¹)) (indexDensity_coe R Hg σK) _
      fun q _ => ?_
    have hq := (hmain q).2
    have hr := Hg.finrank_dolbeaultCochains hP ρ dπ σK σ hρd hσd q
    obtain ⟨T, h1, h2, h3⟩ := hq
    refine ⟨T, h1, ?_, h3⟩
    rw [h2, hr]

end Langlands.RealReductive
