import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.LieKernel.Representatives

/-! # Matched measure families from identified centralizers

The existence of matched normalized measure families at corresponding regular
points of a nonstandard triple, `TripleMatchedFamiliesStatement`, is split here
into three inputs: finite transversals of the regular rational classes
(`LieKernel.ToralRepsStatement`), existence of orbit measures for every
normalization of the centralizer Lie measure, and the identification of
rational centralizers through the very conjugators that move two corresponding
regular points to the pinned tori. -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open MeasureTheory

attribute [local instance] lieTopology lieMeasurable

/-- Two conjugators moving rational regular points `Y` and `Z` to corresponding
points `X` and `T.lieMap X` of the pinned tori identify the rational
centralizers: some `F`-linear isomorphism `e` matches every centralizer
direction `V` with a direction `e V` such that, for every toral point `U`,
`g` moves `V` to `U` exactly when `h` moves `e V` to `T.lieMap U`; moreover `g`
moves every centralizer direction into the pinned torus. -/
def IdentifiedCentralizersStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B) (X : ToralPoint A.datum K),
    ToralRegular X → ∀ (Y : A.lie) (Z : B.lie) (g : Lie.AffinePoints A.group K)
      (h : Lie.AffinePoints B.group K), AtTorus A g Y X → AtTorus B h Z (T.lieMap X) →
      ∃ e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z,
        (∀ V : centralizerLie A Y, ∃ U, AtTorus A g V.val U) ∧
        ∀ (V : centralizerLie A Y) (U : ToralPoint A.datum K),
          AtTorus A g V.val U ↔ AtTorus B h (e V).val (T.lieMap U)

/-- At every rational point of a regular stable toral class, orbit measures
exist, and they exist with any prescribed additive Haar measure on the rational
centralizer Lie algebra. -/
def OrbitMeasuresExistStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    (A : DiagramPinned F K) (dg : AmbientHaar A) (X : ToralPoint A.datum K), ToralRegular X →
    ∀ Y ∈ stableToralClass A.pin X,
      Nonempty (OrbitMeasures dg Y) ∧
      ∀ dV : Measure (centralizerLie A Y), dV.IsAddHaarMeasure →
        ∃ m : OrbitMeasures dg Y, m.dV = dV

/-- Finite transversals, orbit measures and identified centralizers give
matched measure families for nonstandard triples. -/
def TripleFamiliesReductionStatement : Prop :=
  LieKernel.ToralRepsStatement → OrbitMeasuresExistStatement →
    IdentifiedCentralizersStatement → TripleMatchedFamiliesStatement

end Langlands.Endoscopy.Nonstandard
