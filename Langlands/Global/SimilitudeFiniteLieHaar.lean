import Langlands.Global.FiniteAdelicLatticeHaar
import Langlands.Global.SimilitudeFiniteTraceTransport

/-! # Finite trace compatibility as a comparison of Haar volume ratios -/

noncomputable section

open MeasureTheory Module
open scoped TensorProduct ENNReal

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.RationalLattice

attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "Af" => FiniteAdeles ℚ
local notation "LieF" s:max => (Af ⊗[ℚ] (AlgebraInvolution.lieAlgebra s))

private local instance (s : AlgebraInvolution ℚ B) : TopologicalSpace (LieF s) :=
  moduleTopology Af (LieF s)

/-- The Borel σ-algebra of the finite adelic Lie algebra in its module topology. -/
abbrev finiteLieBorel : MeasurableSpace (LieF σ) := borel _

attribute [local instance] finiteLieBorel

/-- Additive Haar normalization by the regular trace on the finite adelic Lie algebra. -/
def HasFiniteLieTraceNormalization (η : Measure (LieF σ)) : Prop :=
  η.IsAddHaarMeasure ∧
    ∀ (L : Submodule ℤ σ.lieAlgebra) [Submodule.IsLattice ℚ L]
      (b : Basis (Fin (finrank ℤ L)) ℤ L),
      η (completedIntegralLattice L) ^ 2 * adelicGramWeight σ.lieAlgebraTraceForm b = 1

/-- For a simple algebra, the regular trace normalizes additive Haar on the finite adelic
Lie algebra. Any full order supplies a reference lattice for the construction. -/
theorem exists_hasFiniteLieTraceNormalization [Module.Finite ℚ B] [IsSimpleRing B]
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ η : Measure (LieF σ), σ.HasFiniteLieTraceNormalization η := by
  let L := σ.congruenceLieLatticeInLie Λ 1
  let : Submodule.IsLattice ℚ L :=
    σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan one_ne_zero
  exact exists_addHaar_completedIntegralLattice_sq_mul_gramWeight_eq_one
    σ.lieAlgebraTraceForm σ.lieAlgebraTraceForm_nondegenerate L

/-- The finite Haar volume of a principal congruence subgroup divided by the additive Haar
volume of the corresponding completed Lie lattice. -/
def finiteCongruenceLieVolumeRatio (μ : Measure σ.FiniteAdelicPoints)
    (η : Measure (LieF σ)) (Λ : Subring B) (N : ℕ) : ℝ≥0∞ :=
  μ (σ.congruencePoints Λ N) / η (completedIntegralLattice (σ.congruenceLieLatticeInLie Λ N))

/-- With the regular-trace normalization, the square of the group-to-Lie volume ratio
is the trace-weighted squared congruence volume. -/
theorem HasFiniteLieTraceNormalization.finiteCongruenceTraceVolume_eq [Module.Finite ℚ B]
    {η : Measure (LieF σ)} (hη : σ.HasFiniteLieTraceNormalization η)
    (μ : Measure σ.FiniteAdelicPoints) {Λ : Subring B}
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (σ.congruenceLieLattice Λ N)) :
    σ.finiteCongruenceTraceVolume μ b = σ.finiteCongruenceLieVolumeRatio μ η Λ N ^ 2 := by
  let L := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ L := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let : η.IsAddHaarMeasure := hη.1
  let u := b.map (σ.congruenceLieLatticeEquiv Λ N).symm
  have hg : adelicGramWeight σ.lieAlgebraTraceForm u =
      ENNReal.ofReal |((traceGramDet (fun i => (b i : B))) : ℝ)| := by
    have hmat : σ.lieAlgebraTraceForm.toMatrix (u.extendOfIsLattice ℚ) =
        Matrix.of (fun i j => Langlands.Algebra.regularTrace ℚ B ((b i : B) * (b j : B))) := by
      ext i j
      simp [u, lieAlgebraTraceForm]
    rw [adelicGramWeight, hmat, traceGramDet]
    rfl
  have hm : η (completedIntegralLattice L) ^ 2 * adelicGramWeight σ.lieAlgebraTraceForm u = 1 :=
    (measure_completedIntegralLattice_sq_mul_gramWeight_eq η σ.lieAlgebraTraceForm L L u
      (finBasis ℤ L)).trans (hη.2 L (finBasis ℤ L))
  have hw : adelicGramWeight σ.lieAlgebraTraceForm u = (η (completedIntegralLattice L) ^ 2)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hm)
  rw [finiteCongruenceTraceVolume, ← hg, hw, finiteCongruenceLieVolumeRatio,
    div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global

open Shimura Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel finiteLieBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

/-- The finite compatibility condition at a full order is equivalent to equality of the
group-to-Lie volume ratios at all sufficiently divisible positive levels. -/
theorem AreFiniteCongruenceTraceCompatible.iff_volumeRatio_eq
    {σ τ : AlgebraInvolution ℚ B} {μ : Measure σ.FiniteAdelicPoints}
    {ν : Measure τ.FiniteAdelicPoints}
    {η : Measure (FiniteAdeles ℚ ⊗[ℚ] σ.lieAlgebra)}
    {θ : Measure (FiniteAdeles ℚ ⊗[ℚ] τ.lieAlgebra)}
    (hη : σ.HasFiniteLieTraceNormalization η) (hθ : τ.HasFiniteLieTraceNormalization θ)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    AreFiniteCongruenceTraceCompatible σ τ μ ν Λ ↔
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
        σ.finiteCongruenceLieVolumeRatio μ η Λ N = τ.finiteCongruenceLieVolumeRatio ν θ Λ N := by
  constructor
  · rintro ⟨N₀, hN₀, h⟩
    refine ⟨N₀, hN₀, fun N hN hdiv => ?_⟩
    let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
    let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
      Module.Finite.of_fg (congruenceLieLattice_fg σ Λ hfg hspan hN)
    let : Module.Finite ℤ (τ.congruenceLieLattice Λ N) :=
      Module.Finite.of_fg (congruenceLieLattice_fg τ Λ hfg hspan hN)
    let b := finBasis ℤ (σ.congruenceLieLattice Λ N)
    let c := finBasis ℤ (τ.congruenceLieLattice Λ N)
    apply (ENNReal.pow_right_strictMono (by decide : (2 : ℕ) ≠ 0)).injective
    exact (hη.finiteCongruenceTraceVolume_eq σ μ hfg hspan hN.ne' b).symm.trans
      ((h N hN hdiv b c).trans (hθ.finiteCongruenceTraceVolume_eq τ ν hfg hspan hN.ne' c))
  · rintro ⟨N₀, hN₀, h⟩
    refine ⟨N₀, hN₀, fun N hN hdiv b c => ?_⟩
    rw [hη.finiteCongruenceTraceVolume_eq σ μ hfg hspan hN.ne' b,
      hθ.finiteCongruenceTraceVolume_eq τ ν hfg hspan hN.ne' c, h N hN hdiv]

end Langlands.Global
