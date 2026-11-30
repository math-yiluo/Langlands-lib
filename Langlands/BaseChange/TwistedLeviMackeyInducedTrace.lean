import Langlands.BaseChange.RelativeInductionStageTrace
import Langlands.BaseChange.TwistedLeviJacquetExactness
import Langlands.BaseChange.TwistedLeviJacquetTransitivity
import Langlands.BaseChange.TwistedLeviMackeyExpansion
import Langlands.LocalField.CharZeroPadicRealization

/-! # Trace comparisons for the identity and transitivity of relative Jacquet quotients -/

noncomputable section

set_option maxHeartbeats 1200000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis Induction MeasureTheory
open NestedInductionProof (leviCast)

universe u v w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {n : ℕ} {B C D : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (σ : E ≃ₐ[F] E) (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
  {X : Type w} [AddCommGroup X] [Module ℂ X]

local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

/-- A Jacquet quotient by the trivial radical leaves a relative induced trace unchanged. -/
theorem relativeInducedDistribution_jacquet_self
    (h : C = D) (hCD : C.parabolic E ≤ D.parabolic E)
    (Ξ : Representation ℂ (D.Levi E) X)
    (a : Ξ.Equiv (Ξ.comp (leviAut σ D).toMonoidHom))
    (hI : IsAdmissible (Ind[B,D] Ξ))
    (hJ : IsAdmissible (Ind[B,C] (relJacquet hCD Ξ))) :
    relativeInducedDistribution (B := B) (C := C) σ μ (relJacquet hCD Ξ)
        (relJacquetSigmaIntertwiner σ hCD a) hJ =
      relativeInducedDistribution (B := B) (C := D) σ μ Ξ a hI := by
  subst C
  obtain ⟨_, htr⟩ := twistedDistribution_relInduced_congr (B := B) (C := D) (D := D)
    μ σ rfl (relJacquet hCD Ξ) Ξ (relJacquetSigmaIntertwiner σ hCD a) a
    (relJacquetSelf Ξ) (relJacquetSelf_twist σ a) hJ
  exact htr

/-- Taking relative Jacquet quotients successively computes the same induced trace as
restriction directly to the finest Levi. -/
theorem relativeInducedDistribution_jacquet_transitivity
    {A : BlockShape n} (hDA : D.parabolic E ≤ A.parabolic E)
    (hCD : C.parabolic E ≤ D.parabolic E)
    (ρ : Representation ℂ (A.Levi E) X)
    (a : ρ.Equiv (ρ.comp (leviAut σ A).toMonoidHom))
    (hI : IsAdmissible (Ind[B,C] (relJacquet hCD (relJacquet hDA ρ))))
    (hJ : IsAdmissible (Ind[B,C] (relJacquet (hCD.trans hDA) ρ))) :
    relativeInducedDistribution (B := B) (C := C) σ μ (relJacquet hCD (relJacquet hDA ρ))
        (relJacquetSigmaIntertwiner σ hCD (relJacquetSigmaIntertwiner σ hDA a)) hI =
      relativeInducedDistribution (B := B) (C := C) σ μ (relJacquet (hCD.trans hDA) ρ)
        (relJacquetSigmaIntertwiner σ (hCD.trans hDA) a) hJ := by
  let J := relJacquet hCD (relJacquet hDA ρ)
  let K := relJacquet (hCD.trans hDA) ρ
  let aJ := relJacquetSigmaIntertwiner σ hCD (relJacquetSigmaIntertwiner σ hDA a)
  let aK := relJacquetSigmaIntertwiner σ (hCD.trans hDA) a
  let e : J.Equiv (K.comp (leviCast E (rfl : C = C)).toMonoidHom) :=
    relJacquetTransitivity hDA hCD ρ
  have he : ∀ x, e (aJ x) = aK (e x) := relJacquetTransitivity_twist hDA hCD σ a
  obtain ⟨_, htr⟩ := twistedDistribution_relInduced_congr (B := B) (C := C) (D := C)
    μ σ rfl J K aJ aK e he hI
  exact htr

omit [Field F] [TopologicalSpace F] [Algebra F E] [IsModuleTopology F E] [IsTopologicalRing E] in
/-- Relative Jacquet quotients preserve admissibility and finite length on the original
characteristic-zero local field. -/
theorem relJacquet_admissible_finiteLength_of_charZero
    [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    (hCD : C.parabolic E ≤ D.parabolic E) (ρ : Representation ℂ (D.Levi E) X)
    (hρ : IsAdmissible ρ) (hlen : (SmoothRep.of ρ hρ.1).HasFiniteLength) :
    ∃ hJ : IsAdmissible (relJacquet hCD ρ),
      (SmoothRep.of (relJacquet hCD ρ) hJ.1).HasFiniteLength := by
  let T := CharZeroLocalField.topologicalData E
  obtain ⟨R, heq⟩ := Aubert.exists_refinement_of_cuts_subset D C
    (cuts_subset_of_parabolic_le hCD)
  subst C
  exact ⟨relJacquet_isAdmissible T D R hCD (ρ := ρ) hρ,
    relJacquet_finiteLength T D R hCD (ρ := ρ) hρ.1 hlen⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
