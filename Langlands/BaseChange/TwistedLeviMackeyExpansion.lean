import Langlands.BaseChange.TwistedLeviMackeyRefinements

/-! # The geometric trace expansion for relative descent -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v w

variable {F : Type u} [Field F] [TopologicalSpace F] {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  {n : ℕ} {B : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (σ : E ≃ₐ[F] E) (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]

local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

/-- The unnormalized relative induced trace, with the operator induced from the
given coefficient intertwiner. -/
def relativeInducedDistribution {C : BlockShape n} {X : Type w} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (C.Levi E) X)
    (a : Ξ.Equiv (Ξ.comp (leviAut σ C).toMonoidHom))
    (hI : IsAdmissible (Ind[B,C] Ξ)) : Distribution (B.Levi E) :=
  twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C Ξ a).toLinearMap

/-- The finite list of source refinements in the geometric lemma computes
precomposition of a relative induced distribution by the descent test map.
On the diagonal the list includes the full source. -/
structure HasLeviDescentGeometricExpansion (C D : ProperRefinement E B)
    (test : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E))
    {b : ℕ} (R : Fin b → BlockRefinement D.1) : Prop where
  diagonal : C = D → ∃ i, D.further (R i) = D
  trace_sum :
    ∀ (X : Type w) [AddCommGroup X] [Module ℂ X]
      (Ξ : Representation ℂ (D.1.Levi E) X) (hΞ : IsAdmissible Ξ),
      (SmoothRep.of Ξ hΞ.1).HasFiniteLength →
    ∀ (a : Ξ.Equiv (Ξ.comp (leviAut σ D.1).toMonoidHom))
      (hI : IsAdmissible (Ind[B,D.1] Ξ)),
      let J := fun i => relJacquet (D.further_le (R i)) Ξ
      let aJ := fun i => relJacquetSigmaIntertwiner σ (D.further_le (R i)) a
      ∃ hF : ∀ i, IsAdmissible (Ind[B,(D.further (R i)).1] (J i)),
        relativeInducedDistribution σ μ Ξ a hI ∘ₗ test =
          ∑ i, relativeInducedDistribution σ μ (J i) (aJ i) (hF i)

end Langlands.BaseChange.TwistedLeviPaleyWiener
