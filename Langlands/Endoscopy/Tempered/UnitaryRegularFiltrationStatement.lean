import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Langlands.Endoscopy.Generic.UnitaryFiltration

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Whittaker
open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear Shimura.KottwitzDual
open scoped _root_.Matrix

/-- Transport the pinned Whittaker tests to any unitary nilpotent with one Jordan block. -/
def UnitaryRegularFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [IsModuleTopology F Y] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]
      (e : OpenPartialHomeomorph Y G) (d : Y → Module.End F Y),
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
      (∀ z w, (d z w).val = z.val * w.val - w.val * z.val) →
      ∀ y : Y, IsNilpotent y.val → y.val ^ n ≠ 0 →
        let J := signedAntidiagonal (n+1) (Extension a)
        let U := (upperUnipotent (n+1) (Extension a)).subgroupOf G
        ∃ (Q : GeneralLinear (n+1) (Extension a)) (r : Extension a) (φ : G ≃ₜ* G),
          r ≠ 0 ∧ Q.valᴴ * J * Q.val = r • J ∧
          (Q⁻¹).val * y.val * Q.val = opposite n (Extension a) ∧
          (∀ g, (φ g).val = Q⁻¹ * g.val * Q) ∧
          Module.finrank F (LinearMap.range (d y)) = (n+1)*n ∧
          ∀ (μ : Measure G) [μ.IsHaarMeasure] (dY : AdditiveHaarMeasure Y),
            PolarFiltration.{0,0} μ (U.comap φ.toMonoidHom)
              ((unitaryWhittaker (conjugation a) n ψ c).comp (φ.toMonoidHom.subgroupComap U))
              ψ ((c : F) • lieTrace a (n+1)) dY e y (d y)

end Langlands.Endoscopy.Tempered
