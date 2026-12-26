import Langlands.Endoscopy.Generic.SignedFiltration
import Langlands.Endoscopy.Generic.SignedBracketsProof
import Langlands.Endoscopy.Generic.SignedContractionProof
import Langlands.Endoscopy.Generic.SignedDirectionsProof
import Langlands.Endoscopy.Generic.InvolutionPushProof
import Langlands.Endoscopy.Generic.ExponentialFiltrationProof

/-! # Signed matrix realization of the twisted filtration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace Whittaker
open scoped Pointwise _root_.Topology NNReal _root_.Matrix.Norms.Elementwise
universe h o k
namespace SignedFiltration

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

private theorem upper (F : Type) [Field F] [Algebra F E] (B : Matrix (Fin n) (Fin n) E) :
    (∀ j k, k ≤ j → B j k = 0) ↔ strictUpperProjection F E n B = B := by
  constructor
  · intro h
    ext j k
    by_cases hj : j < k
    · simp [strictUpperProjection, hj]
    · simp [strictUpperProjection, hj, h j k (le_of_not_gt hj)]
  · intro h j k hj
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) E => X j k) h.symm
    simpa [strictUpperProjection, not_lt.mpr hj] using he

private theorem lower (F : Type) [Field F] [Algebra F E] (B : Matrix (Fin n) (Fin n) E) :
    (∀ j k, j < k → B j k = 0) ↔ strictUpperProjection F E n B = 0 := by
  constructor
  · intro h
    ext j k
    by_cases hj : j < k
    · simp [strictUpperProjection, hj, h j k hj]
    · simp [strictUpperProjection, hj]
  · intro h j k hj
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) E => X j k) h
    simpa [strictUpperProjection, hj] using he

private theorem phase [TopologicalSpace F] (ψ : UnitaryAdditiveCharacter F)
    {L : Type} [AddCommGroup L] [Module F L] (β : LinearMap.BilinForm F L)
    (x y : L) (t : Fˣ) (r : F) (hr : β x y = r) :
    (Circle.toUnits (ψ ((((t ^ 2)⁻¹ : Fˣ) : F) * r)))⁻¹ = inversePhase ψ β x t y := by
  rw [← map_inv]
  change _ = Circle.toUnits (ψ.toAddChar (β (-((t ^ 2)⁻¹ • x)) y))
  rw [map_neg, LinearMap.neg_apply, AddChar.map_neg_eq_inv, Units.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hr]

end SignedFiltration

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open SignedFiltration in
set_option maxHeartbeats 2400000 in
theorem signedFiltration : SignedFiltrationStatement.{h,o,k} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _
    X Y T _ _ _ _ _  _ _ _ _ _ _  _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ _ _ _ σ hσ n ψ i q z G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ U χ m δ l r A ι hemb hfixed hi hp hz hdim
  let N := Matrix (Fin (n+1)) (Fin (n+1)) E
  let ringN : NormedRing N :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup N),
      (inferInstance : Ring N) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F N :=
    { (inferInstance : Algebra F N) with norm_smul_le := fun c B => (norm_smul c B).le }
  have : @CompleteSpace N ringN.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin (n+1) → Fin (n+1) → E))
  have : @IsUltrametricDist N ringN.toDist :=
    inferInstanceAs (IsUltrametricDist (Fin (n+1) → Fin (n+1) → E))
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  let ρ : G →* N := Units.coeHom N
  have hρ : Topology.IsOpenEmbedding ρ := Units.isOpenEmbedding_val
  obtain ⟨h1, hmul, -, -, htw, -⟩ := signedTrace σ hσ (n+1)
  obtain ⟨hθ, hθθ, V, e, f, hV, hV1, hconj, he, -, hex, heq, hf, hf1, hfv, hfe, push⟩ :=
    involutionPush θ ι ρ i (signedAdjoint σ (n+1)).toContinuousLinearMap hρ hemb hfixed
      h1 hmul htw hi
  obtain ⟨β₀, γ, β, b, b', d, d', hβ₀, hβ, hd', hs, hn, hs', hn', hb, hb', hres,
    hpair, hsplit, hsk, hpol, hqq, hsk', hpol', hker, hker', hzero⟩ :=
    signedBrackets σ hσ n i.toLinearEquiv q.toLinearMap z hi hp hz
  obtain ⟨hu, hQ, hχ, hθu, hθq, a, hθa, ha, hnear⟩ := signedDirections σ hσ n ψ
  obtain ⟨hcon, D, C, hC, hD, hbds⟩ := signedContraction (n+1) i a ha
  let p := fun y : (X × Y) × T => ((y.1.1,(0 : Y)),q y.2)
  have hup (y) : (∀ j k, k ≤ j → i y j k = 0) ↔ p y = y := by
    rw [upper F, ← hp, i.injective.eq_iff]
  have hlo (y) : (∀ j k, j < k → i y j k = 0) ↔ p y = 0 := by
    rw [lower F, ← hp, map_eq_zero_iff i i.injective]
  have hsrc : ∀ᶠ y in 𝓝 (0 : (X × Y) × T), y ∈ e.source := e.open_source.mem_nhds he
  have ht : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
  have hdir : ∀ᶠ y in 𝓝 (0 : (X × Y) × T), ∀ t : Fˣ,
      let g := a t * e y * (a t)⁻¹
      (g ∈ U ↔ p y = y) ∧ (g ∈ lowerTriangularSubgroup (n+1) E ↔ p y = 0) ∧
      ∀ u : U, g = u.val → (χ u)⁻¹ = inversePhase ψ β₀ (0,z) t y := by
    filter_upwards [hsrc, ht.eventually hnear] with y hy hy'
    intro t
    obtain ⟨hU, hL, hval⟩ := hy' (e y) (hex y hy).1 t
    refine ⟨hU.trans (hup y), hL.trans (hlo y), ?_⟩
    intro u hu'
    rw [hval u hu']
    apply phase
    rw [hβ₀]
    change Algebra.trace F E (Matrix.trace (i (0,z) * i y)) = _
    rw [hz, (signedShift σ n).2.2.1]
  obtain ⟨Z, s, hzo, hzc, hs1, ht0, hdual, htests⟩ :=
    exponentialFiltration.{0,h,0,o,k} (N := N) θ ι e f i.toContinuousLinearMap ρ b b' ψ z hs hn hs' hn'
      β₀ d d' q U (lowerTriangularSubgroup (n+1) E) χ a D C l hθ hθθ hemb.injective
      hemb.continuous (fun j => (hfixed _).mpr ⟨j,rfl⟩) i.toHomeomorph.isEmbedding hρ.injective he
      (fun y hy => (hex y hy).1) (hsrc.mono fun y hy => (hex y hy).2.2) hf hfe hb hb'
      hres hpair hsplit hsk hpol hqq hsk' hpol' hker hker' hzero (Nat.add_sub_of_le hdim).symm
      hu hQ hχ hθu hθq hθa hC (fun t y hy hw => heq (a t) y hy _ hw (hD t y)) hdir
      (fun t h y => ⟨fun hy => (hbds t h y).1 ((hup y).mpr hy),
        fun hy => (hbds t h y).2 ((hlo y).mpr hy)⟩) hcon
  refine ⟨V, f, β, hs', hn', d', Z, s, hV, hV1, hconj, hf, hf1, hfv, ?_, hβ, hd',
    hzo, hzc, hs1, ht0, hdual, ?_⟩
  · intro v hv
    rw [(hfe v hv).2]
    exact (hex _ (hfe v hv).1).1
  intro μ _ _ ν _ _ dT
  obtain ⟨c, P, u, hc, hhaar, hright, hpush, hfib, hu1, hmass⟩ :=
    push μ ν dT.measure Z hzo hzc
  have hvol := hmass (fun j => s ^ j) ht0
  refine ⟨c, P, u, hc, hhaar, hright, hpush, hfib, hu1, hvol, ?_⟩
  intro _ O _ Γ r₀
  exact htests μ (c • ν) V P u dT Γ r₀ hpush hfib (hV.isOpen.mem_nhds hV1)
    hV.isOpen hconj hfv hu1 hvol

end Langlands.Endoscopy.Generic
