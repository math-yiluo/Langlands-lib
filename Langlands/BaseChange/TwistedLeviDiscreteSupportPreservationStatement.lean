import Langlands.BaseChange.TwistedLeviDiscreteSupportFinitenessStatement
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement

/-!
# Preservation of discrete infinitesimal characters under relative descent

For a Levi product `M_B = ∏ᵢ GL_{Bᵢ}(E)` over a cyclic extension `E/F` and a refinement `C` of
`B`, let `CT` realize twisted induction from `M_C` to `M_B` (`IsLeviInductionTransfer`) and let
`L` realize the twisted relative Jacquet trace (`IsLeviJacquetTransfer`). Composition with
`L ∘ₗ CT` acts on twisted characters as `i_C ∘ r_C`. The statement asserts that it preserves
`leviDiscreteSupportSpan`, the span of the irreducible twisted characters with discrete
infinitesimal character: Rogawski (1988), proof of Proposition 11.2; Bernstein–Deligne–Kazhdan
(1986), §4.3. Stated as a proposition, not proved here. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

/-- For Haar measures `μ` on `M_B` and `ν` on the Levi product of a refinement `C` of `B`, if
`CT` realizes twisted induction from `M_C` to `M_B` and `L` realizes the twisted relative
Jacquet trace from `M_B` to `M_C`, then composition with `L ∘ₗ CT` maps
`leviDiscreteSupportSpan σ B μ` into itself. Rogawski (1988), proof of Proposition 11.2;
Bernstein–Deligne–Kazhdan (1986), §4.3. -/
def TwistedLeviDiscreteSupportPreservationStatement.{u, v, z} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hE : IsCyclicAlgebra σ l) →
    haveI : Module.Finite F E := hE.1
    letI : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
    haveI : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
    haveI : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
    haveI : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := fun C =>
      levi_locallyCompactSpace_of_finite F E C
    haveI : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) := fun C =>
      levi_totallyDisconnectedSpace_of_finite F E C
    ∀ (B C : BlockShape n) (hCB : C.parabolic E ≤ B.parabolic E)
      (μ : Measure (B.Levi E)) [μ.IsHaarMeasure] (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]
      (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.Levi E))
      (L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)),
      IsLeviInductionTransfer.{u, v, z} σ B μ C ν CT →
      IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L →
      ∀ x ∈ leviDiscreteSupportSpan.{u, v, z} σ B μ,
        x ∘ₗ (L ∘ₗ CT) ∈ leviDiscreteSupportSpan.{u, v, z} σ B μ

end Langlands.BaseChange.TwistedLeviPaleyWiener
