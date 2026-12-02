import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # Uniform coefficients for compact restrictions of Fourier transforms -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Set

universe u v w

private theorem exists_uniform_dual_expansion {V : Type v} [AddCommGroup V] [Module ℂ V]
    {I : Type w} (T : I → Module.Dual ℂ V)
    [FiniteDimensional ℂ (Submodule.span ℂ (range T))]
    (hT : ∀ f : V, ∃ M : ℝ, ∀ i, ‖T i f‖ ≤ M) :
    ∃ (n : ℕ) (j : Fin n → I) (a : I → Fin n → ℂ) (M : ℝ),
      0 ≤ M ∧ (∀ i k, ‖a i k‖ ≤ M) ∧
      ∀ i f, T i f = ∑ k, a i k * T (j k) f := by
  classical
  obtain ⟨L, hL, hS, hIndep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range T)
  choose j hj using hL
  let W := Submodule.span ℂ (range L)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range L)
  let b := Module.Basis.span hIndep
  have hEval : Surjective W.subtype.flip := LinearMap.flip_surjective_iff₁.mpr W.injective_subtype
  choose f hf using fun k => hEval (b.coord k)
  choose C hC using fun k => hT (f k)
  let t (i : I) : W := ⟨T i, by
    change T i ∈ Submodule.span ℂ (range L)
    rw [hS]
    exact Submodule.subset_span (mem_range_self i)⟩
  refine ⟨_, j, fun i k => T i (f k), ∑ k, |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i k => (hC k i).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ k))), ?_⟩
  intro i g
  have hCoeff (k : _) : b.repr (t i) k = T i (f k) :=
    (DFunLike.congr_fun (hf k) (t i)).symm
  let eval := Module.Dual.eval ℂ V g ∘ₗ W.subtype
  calc
    T i g = eval (t i) := rfl
    _ = eval (∑ k, b.repr (t i) k • b k) := congrArg eval (b.sum_repr (t i)).symm
    _ = ∑ k, T i (f k) * T (j k) g := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hCoeff, smul_eq_mul]
      change T i (f k) * (b k).val g = T i (f k) * T (j k) g
      rw [show (b k).val = L k from Module.Basis.coe_span_apply hIndep k, ← hj k]

/-- On tests supported in a fixed compact set, a pointwise bounded family in `J(ω)` has
Fourier transforms expressed as combinations of the transforms of finitely many selected
members of the family, with uniformly bounded coefficients. -/
def UniformCompactFourierExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
    [MeasurableSpace A] [BorelSpace A]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
    (ω K : Set A), IsCompact ω → IsCompact K →
    ∀ {I : Type w} (T : I → Distribution A),
      (letI := IsModuleTopology.isTopologicalRing F A; ∀ i, T i ∈ invariantSupportedIn ω) →
      (∀ f : SchwartzBruhat A, ∃ M : ℝ, ∀ i, ‖T i f‖ ≤ M) →
      ∃ (n : ℕ) (j : Fin n → I) (a : I → Fin n → ℂ) (M : ℝ),
        0 ≤ M ∧ (∀ i k, ‖a i k‖ ≤ M) ∧
        ∀ i (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ K →
          distributionFourier ψ hs hn μ (T i) f =
            ∑ k, a i k * distributionFourier ψ hs hn μ (T (j k)) f

theorem exists_uniform_fourier_expansion : UniformCompactFourierExpansionStatement.{u, v, w} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ ψ B hs hn μ ω K hω hK I T hSupp hT
  let := IsModuleTopology.isTopologicalRing F A
  let e := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let L := e.annihilator K
  let R := restrictToLatticeTests L
  let W := (invariantSupportedIn ω).map R
  have : FiniteDimensional ℂ W := lieAlgebraHoweFiniteness F A ω hω L (e.isOpen_annihilator hK)
  let S := Submodule.span ℂ (range fun i => R (T i))
  have hSW : S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map_of_mem (hSupp i)
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion hSW) (Submodule.inclusion_injective hSW)
  obtain ⟨n, j, a, M, hM, ha, hEq⟩ := exists_uniform_dual_expansion
    (V := ↥(latticeInvariantTests L)) (fun i => R (T i)) (fun f => hT f.val)
  refine ⟨n, j, a, M, hM, ha, fun i f hf => ?_⟩
  let g := pairingFourierSB ψ hs hn μ f
  have hg : g ∈ latticeInvariantTests L := by
    intro t ht x
    change (∫ y, pairingCharacter ψ B (x + t) y * f y ∂μ.measure) =
      ∫ y, pairingCharacter ψ B x y * f y ∂μ.measure
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : f y = 0
    · simp [hy]
    · have hty := (e.mem_annihilator.mp ht) y (hf hy)
      rw [e.map_add_left, e.symm t y, hty, mul_one]
  exact hEq i ⟨g, hg⟩

end Langlands.HarmonicAnalysis.UnitConjugation
