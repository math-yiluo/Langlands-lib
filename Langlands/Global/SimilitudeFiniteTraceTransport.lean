import Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceProof
import Langlands.Global.SimilitudeFiniteCongruenceHaar
import Langlands.Global.SimilitudeFiniteTraceCompatibility

/-! # Finite trace compatibility and Haar transport -/

noncomputable section

open MeasureTheory Module
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Shimura Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel
private local instance {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) :
    BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)

omit [Module.Finite ℚ B] in
/-- The finite condition of `AreTraceCompatible` at a specified order. -/
def AreFiniteCongruenceTraceCompatible (σ σ' : AlgebraInvolution ℚ B)
    (μ : Measure σ.FiniteAdelicPoints) (μ' : Measure σ'.FiniteAdelicPoints) (Λ : Subring B) :
    Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ N : ℕ, 0 < N → N₀ ∣ N →
      ∀ (b : Basis (Fin (finrank ℤ (σ.congruenceLieLattice Λ N))) ℤ
          (σ.congruenceLieLattice Λ N))
        (b' : Basis (Fin (finrank ℤ (σ'.congruenceLieLattice Λ N))) ℤ
          (σ'.congruenceLieLattice Λ N)),
        σ.finiteCongruenceTraceVolume μ b = σ'.finiteCongruenceTraceVolume μ' b'

/-- Haar transport along a finite adelic intertwiner preserves trace compatibility at every
full order. -/
theorem AreFiniteCongruenceTraceCompatible.map [Nontrivial B]
    (σ σ' : AlgebraInvolution ℚ B) (e : Bf ≃ₐ[Af] Bf)
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    (μ : Measure σ.FiniteAdelicPoints) [μ.IsHaarMeasure] (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    AreFiniteCongruenceTraceCompatible σ σ' μ
      (μ.map (finiteAdelicSimilitudesEquiv σ σ' e he).symm) Λ := by
  let Λe := transportedOrder e Λ
  obtain ⟨hefg, hespan, _⟩ := transportedOrder_lattice e Λ hfg hspan
  obtain ⟨N₀, hN₀, hlevel⟩ :=
    similitudeCongruenceVolumeOrderIndependence B σ μ inferInstance Λ Λe hfg hspan hefg hespan
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hdiv b b'
  let L := σ.congruenceLieLattice Λe N
  let : Module.Finite ℤ L := Module.Finite.of_fg (congruenceLieLattice_fg σ _ hefg hespan hN)
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let be := Module.finBasis ℤ L
  have hgram := abs_traceGramDet_eq_transportedOrder σ σ' e he Λ hfg hspan hN be b'
  have hweight := congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) hgram
  simp only [Rat.cast_abs] at hweight
  unfold finiteCongruenceTraceVolume
  rw [measure_congruencePoints_map_finiteAdelicSimilitudesEquiv σ σ' e he μ Λ hfg hspan,
    hweight]
  exact hlevel N hN hdiv b be

/-- For a simple rational algebra and a finite adelic intertwiner, trace compatibility
determines the transported Haar measure. -/
theorem AreFiniteCongruenceTraceCompatible.eq_map [IsSimpleRing B]
    {σ σ' : AlgebraInvolution ℚ B} {μ : Measure σ.FiniteAdelicPoints}
    {μ' : Measure σ'.FiniteAdelicPoints} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {Λ : Subring B} (h : AreFiniteCongruenceTraceCompatible σ σ' μ μ' Λ)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (e : Bf ≃ₐ[Af] Bf) (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x)) :
    μ' = μ.map (finiteAdelicSimilitudesEquiv σ σ' e he).symm := by
  let f := (finiteAdelicSimilitudesEquiv σ σ' e he).symm
  let μe := μ.map f
  let : μe.IsHaarMeasure := f.isHaarMeasure_map μ
  obtain ⟨N₀, hN₀, hlevel⟩ := h
  obtain ⟨Ne, hNe, helevel⟩ := AreFiniteCongruenceTraceCompatible.map σ σ' e he μ Λ hfg hspan
  let N := N₀ * Ne
  have hN : 0 < N := Nat.mul_pos hN₀ hNe
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ Λ hfg hspan hN)
  let : Module.Finite ℤ (σ'.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ' Λ hfg hspan hN)
  let b := Module.finBasis ℤ (σ.congruenceLieLattice Λ N)
  let b' := Module.finBasis ℤ (σ'.congruenceLieLattice Λ N)
  exact σ'.haar_eq_of_finiteCongruenceTraceVolume_eq μe μ' hfg hspan hN.ne' b'
    ((hlevel N hN (dvd_mul_right N₀ Ne) b b').symm.trans
      (helevel N hN (dvd_mul_left Ne N₀) b b'))

end Langlands.Global
