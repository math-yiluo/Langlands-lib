import Langlands.Representation.RealReductive.UnitaryProductFactors
import Langlands.Shimura.PEL.HarrisShelstadRankOneQuotientNormalization

/-!
# Trace density in a singleton unitary factor

Evaluation at the unique index carries the matrix exponential and the
real trace form to those of the single matrix factor.
-/

open Filter Langlands.LinearLieGroup Langlands.Shimura Langlands.Shimura.KottwitzReal
  MeasureTheory Set Topology
open scoped Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Unique ι] [Fintype ι]

local notation "A" n:max => ProductMatrices ι n
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "eval" n:max => AlgEquiv.funUnique ℝ ι (Mat n)

/-- Evaluate the skew-adjoint commutant of a singleton product at its
unique index. -/
def unitarySingleSkewCommutantEquiv [DecidableEq ι] {n : ℕ} (p : ι → ℕ) (D : A n) :
    skewCommutant (productUnitaryInvolution ι n p) D ≃ₗ[ℝ]
      skewCommutant (signatureAdjoint n (p default)) (D default) :=
  (eval n).toLinearEquiv.ofSubmodules _ _ (by
    have hmem (X : A n) :
        X ∈ skewCommutant (productUnitaryInvolution ι n p) D ↔
          (eval n) X ∈ skewCommutant (signatureAdjoint n (p default)) (D default) := by
      change (productUnitaryInvolution ι n p X = -X ∧ X * D = D * X) ↔
        (signatureAdjoint n (p default) (X default) = -(X default) ∧
          X default * D default = D default * X default)
      refine ⟨fun h => ⟨congrFun h.1 default, congrFun h.2 default⟩, fun h => ⟨?_, ?_⟩⟩
      · funext i
        rw [Subsingleton.elim i default]
        exact h.1
      · funext i
        rw [Subsingleton.elim i default]
        exact h.2
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (hmem Y).mp hY
    · intro hX
      refine ⟨(eval n).symm X, (hmem _).mpr ?_, (eval n).apply_symm_apply X⟩
      rwa [(eval n).apply_symm_apply])

/-- A trace density in a singleton matrix product gives the same
exponential density scale for the real trace in the matrix factor. -/
theorem HasTraceDensity.hasExponentialDensity_of_singleFactor
    {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    {J : Subgroup (Mat 2)ˣ} [MeasurableSpace J] [BorelSpace J]
    {V : Submodule ℝ (A 2)} {W : Submodule ℝ (Mat 2)}
    {mat : H → A 2} {μ : Measure H} {c : ℝ} (hμ : HasTraceDensity ι 2 μ mat V c)
    (φ : H ≃ₜ J) (hJ : IsExpLieAlgebra J W)
    (hW : V.map (eval 2).toLinearMap = W)
    (hmat : ∀ g : H, (φ g).val.val = mat g default) :
    hJ.HasExponentialDensity (μ.map φ) (rankOneRealTraceForm.restrict W) c := by
  intro b
  let e := (eval 2).toLinearEquiv.ofSubmodules V W hW
  let b₀ := b.map e.symm
  have hcoord (X : V) : (e X).val = (X : A 2) default := rfl
  have hb₀ (i : Fin (Module.finrank ℝ W)) : ((b₀ i).val : A 2) default = (b i).val := by
    rw [← hcoord, Module.Basis.map_apply, e.apply_symm_apply]
  have hgram : (Matrix.of fun i j =>
      ∑ τ : ι, (Matrix.trace ((b₀ i : A 2) τ * (b₀ j : A 2) τ)).re) =
        LinearMap.BilinForm.toMatrix b (rankOneRealTraceForm.restrict W) := by
    ext i j
    simp only [Matrix.of_apply, Fintype.sum_unique, hb₀, LinearMap.BilinForm.toMatrix_apply]
    change (Matrix.trace ((b i).val * (b j).val)).re =
      rankOneRealTraceForm (b i).val (b j).val
    rw [rankOneRealTraceForm_apply]
  unfold HasTraceDensity at hμ
  rw [e.finrank_eq] at hμ
  have hlim := hμ b₀
  rw [hgram] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpre : φ ⁻¹' hJ.exponentialBox b ε =
      mat ⁻¹' ((fun X : V => NormedSpace.exp (X : A 2)) '' {X | ∀ i, |b₀.repr X i| < ε}) := by
    have hrepr (X : V) : b.repr (e X) = b₀.repr X := by
      simp [b₀]
    have hexp (X : V) : (hJ.expG (e X)).val.val = (eval 2) (NormedSpace.exp (X : A 2)) := by
      rw [IsExpLieAlgebra.coe_expG]
      exact (NormedSpace.map_exp (eval 2).toRingHom
        (eval 2).toLinearMap.continuous_of_finiteDimensional (X : A 2)).symm
    ext g
    change φ g ∈ hJ.exponentialBox b ε ↔
      mat g ∈ (fun X : V => NormedSpace.exp (X : A 2)) ''
        {X | ∀ i, |b₀.repr X i| < ε}
    constructor
    · rintro ⟨t, ht, he⟩
      let X := e.symm (b.equivFun.symm t)
      have hX : e X = b.equivFun.symm t := e.apply_symm_apply _
      refine ⟨X, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε] at ht
        simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, ← hrepr,
          hX, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using ht
      · apply (eval 2).injective
        rw [← hexp, hX]
        change hJ.expG (b.equivFun.symm t) = φ g at he
        rw [he, hmat]
        rfl
    · rintro ⟨X, hX, he⟩
      refine ⟨b.equivFun (e X), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]
        simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, Module.Basis.equivFun_apply,
          hrepr, Set.mem_ofPred_eq] using hX
      · change hJ.expG (b.equivFun.symm (b.equivFun (e X))) = φ g
        rw [LinearEquiv.symm_apply_apply]
        apply Subtype.ext
        apply Units.ext
        change NormedSpace.exp (X : A 2) = mat g at he
        rw [hexp, he, hmat]
        rfl
  have hm : (μ.map φ) (hJ.exponentialBox b ε) = μ (φ ⁻¹' hJ.exponentialBox b ε) :=
    φ.toMeasurableEquiv.map_apply _
  simp only [measureReal_def, hm, hpre]

end

end Langlands.RealReductive
