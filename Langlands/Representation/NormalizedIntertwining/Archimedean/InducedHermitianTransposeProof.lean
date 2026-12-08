import Langlands.Global.ArchimedeanCompact
import Langlands.Representation.NormalizedIntertwining.Archimedean.HermitianPairingTranspose
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedAdmissibilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedPairingLieInvariance
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedPairingSeparation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviHermitianPairing
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingInputs
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Hermitian transposition of normalized parabolic induction -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option autoImplicit false

private theorem isMulRightInvariant_haarMeasure_top (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)).IsMulRightInvariant := by
  let μ : Measure G := Measure.haarMeasure ⊤
  change μ.IsMulRightInvariant
  have : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  constructor
  intro g
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- Invariant pairings on the inducing blocks give an invariant pairing separating both
normalized inductions at conjugate-opposite exponents. -/
theorem exists_inducedHermitianPairing (κ : CompactFactor F N) (π π' : Blocks F B)
    (hπ : ∀ i, HasBlockHermitianPairing (π i) (π' i)) (s : Fin B.length → ℂ) :
    ∃ Q : inducedKFinite π s →ₗ⋆[ℂ]
        inducedKFinite π' (fun i => -star (s i)) →ₗ[ℂ] ℂ,
      (∀ f, (∀ g, Q f g = 0) → f = 0) ∧
      (∀ g, (∀ f, Q f g = 0) → g = 0) ∧
      (∀ k f g, Q (inducedRep π s k f) (inducedRep π' (fun i => -star (s i)) k g) = Q f g) ∧
      (∀ (X : Matrix (Fin N) (Fin N) F) f g,
        Q (inducedLie π s (1 ⊗ₜ X) f) g +
          Q f (inducedLie π' (fun i => -star (s i)) (1 ⊗ₜ X) g) = 0) := by
  choose Qi hL hR hK hLie using hπ
  obtain ⟨H, hH, hsepL, hsepR⟩ := exists_leviHermitianPairing π π' Qi hL hR
  let KM := ∀ i : Fin B.length, unitaryCompact F (B.size i)
  let : MeasurableSpace (unitaryCompact F N) := borel _
  let : BorelSpace (unitaryCompact F N) := ⟨rfl⟩
  let : MeasurableSpace KM := borel _
  let : BorelSpace KM := ⟨rfl⟩
  let : CompactSpace (unitaryCompact F N) := compactSpace_unitaryCompact_rclike N
  let (i : Fin B.length) : CompactSpace (unitaryCompact F (B.size i)) :=
    compactSpace_unitaryCompact_rclike (B.size i)
  let μ : Measure (unitaryCompact F N) := Measure.haarMeasure ⊤
  let ν : Measure KM := Measure.haarMeasure ⊤
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have : μ.IsMulRightInvariant := isMulRightInvariant_haarMeasure_top _
  have : ν.IsMulRightInvariant := isMulRightInvariant_haarMeasure_top _
  have hInv (r : KM) {a b : B.Levi F → ℂ}
      (ha : a ∈ kFiniteLeviProduct π) (hb : b ∈ kFiniteLeviProduct π') :
      H (fun m => a (m * compactLeviPoint B r)) (fun m => b (m * compactLeviPoint B r)) = H a b := by
    let q (i : Fin B.length) : Matrix.unitaryGroup (Fin (B.size i)) F := ⟨(r i).val.val, (r i).2⟩
    have hq : (fun i => Unitary.toUnits (q i)) = compactLeviPoint B r :=
      funext fun _ => Units.ext rfl
    rw [← hq]
    exact leviPairing_compact hH hK q ha hb
  obtain ⟨hLeft, hRight⟩ :=
    inducedCompactPairing_separating (s := s) (t := fun i => -star (s i))
      μ ν κ H hInv hsepL hsepR
  exact ⟨inducedCompactPairing μ H, hLeft, hRight, inducedCompactPairing_compact μ H,
    inducedCompactPairing_lie μ hH hLie⟩

private theorem inducedHermitianTransposeFor (κ : ∀ n, CompactFactor F n) :
    InducedHermitianTransposeFor F := by
  intro n B C π π' τ τ' hπ hτ s t
  rintro ⟨p, hp⟩
  obtain ⟨QV, hVL, hVR, hVK, hVLie⟩ :=
    exists_inducedHermitianPairing (κ n) π π' (fun i => (hπ i).2.2) s
  obtain ⟨QW, hWL, _, hWK, hWLie⟩ :=
    exists_inducedHermitianPairing (κ n) τ τ' (fun i => (hτ i).2.2) t
  have hAdm := isAdmissibleGKModule_inducedRep (π := π') (fun i => -star (s i))
    (fun i => (hπ i).2.1.2)
  obtain ⟨S, hS, _, hK, hLie⟩ := exists_injective_hermitianTranspose QV QW
    (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace π' (fun i => -star (s i))) (fun _ hf => hf.1) _)
    hAdm hVL hVR hWL hVK hWK hVLie hWLie
    p.1 hp (fun k v => p.2 (Sum.inl k) v) (fun X v => p.2 (Sum.inr (1 ⊗ₜ X)) v)
  refine ⟨⟨S, ?_⟩, hS⟩
  rintro (k | X) v
  · exact hK k v
  · exact hLie X v

/-- A surjective intertwiner of the conjugate-opposite inductions transposes to
an injective intertwiner over either archimedean field. -/
theorem inducedHermitianTranspose : InducedHermitianTransposeStatement :=
  ⟨inducedHermitianTransposeFor realCompactFactor, inducedHermitianTransposeFor complexCompactFactor⟩

end Langlands.NormalizedIntertwining.Archimedean
