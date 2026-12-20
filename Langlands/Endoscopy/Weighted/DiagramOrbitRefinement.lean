import Langlands.Endoscopy.Weighted.DiagramLeviShift
import Langlands.Endoscopy.Weighted.LeviCoverIndex
import Langlands.Endoscopy.Weighted.RegularLieRepresentatives
import Langlands.Endoscopy.Weighted.RegularToralStabilizer

/-! # Rational and simply connected representatives of the shifted diagram class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality RationalLie MulAction
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- Refine the rational Levi orbits in the shifted class to the actual
adjoint orbits of the Levi in the ambient simply connected cover. -/
def DiagramOrbitRefinementStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n) u v w,
    ToralRegular (diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w))) →
    ∀ Zbar, IsDiagramCentralLie g.pin w Zbar →
    ∀ Z, D.Transports Zbar Z →
      let U := stableToralClass h.pin (L.barredPoint u v)
      let V := stableToralClass n.pin (D.point u v w)
      let π := rationalPoints.map D.f
      U.Nonempty →
      (IsQuasiSplit p.group → V.Nonempty) ∧
      (∀ r : rationalPoints n.group, ∀ x ∈ V, r • x ∈ V) ∧
      ((π.range ⊔ schemeCenterPoints n.group).FiniteIndex ∧
        ∀ r ∈ schemeCenterPoints n.group, ∀ x : n.lie, r • x = x) ∧
      ∃ (ρ : MulAction (rationalPoints n.group) p.lie) (pr : n.lie → p.lie),
        letI := ρ
        (∀ (s : rationalPoints p.group) (y : p.lie), π s • y = s • y) ∧
        (∀ (r : rationalPoints n.group) y, D.shift Z (r • y) = r • D.shift Z y) ∧
        (∀ (r : rationalPoints n.group) x, pr (r • x) = r • pr x) ∧
        Function.LeftInverse pr (D.shift Z) ∧ Set.InjOn pr V ∧
        pr '' V = I.classOf U ∧
        ∀ x ∈ V,
          let X := lieClassPoint K n.group x
          Finite (lieClassIndices K n.group x) ∧
          LieOrbitRepresentatives (rationalPoints n.group) V X ∧
          Finite (Σ i, SCOrbitIndex π (X i)) ∧
          (∀ i, Function.Injective (scOrbitTransporter π (X i))) ∧
          LieOrbitRepresentatives (rationalPoints p.group) (I.classOf U)
            (scOrbitPoint π pr X)

end Langlands.Endoscopy.Weighted
