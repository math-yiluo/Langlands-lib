import Langlands.Endoscopy.Tempered.OrdinaryCutoffStatement
import Langlands.Endoscopy.Tempered.StableNeighborhoodStatement

/-! # From local comparison of transfer factors to ordinary source rows -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i j

/-- Comparison on chart points only. No assertion that any particular group or
Lie orbit meets the chart is part of this condition. -/
def ChartRows.SourceAt {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
    (D : OrdinaryData G H) (e : OpenPartialHomeomorph (Space G) (rationalPoints G))
    {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (y : Space H) (c : I) : Prop :=
  (∀ x ∈ e.source, D.image y x ↔ ∃ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v = e x) ∧
  ∀ x ∈ e.source, ∀ b (v : rationalPoints G), v⁻¹ * T.rep c b * v = e x →
    T.factor c (T.rep c b) = D.Δ y x *
      twistedDiscriminantFactor F (conjugation G (T.rep c b)).toLinearEquiv

/-- Small comparison on an exponential chart forces rational invariance of the
Lie factors everywhere on the rows. For small rows a single geometric group
class with the stated nonemptiness condition gives the whole measured fiber. -/
def SourceNeighborhoodStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom], IsConnectedReductive G →
    ∀ (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G H),
    OrdinaryFinite K D → (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D) →
    KernelRows.Homogeneous D →
    ∀ (hr : ∀ y ∈ D.rows, ∀ x, D.image y x → Regular G x)
    (e : OpenPartialHomeomorph (Space G) (rationalPoints G)), 0 ∈ e.source →
    (∀ z ∈ e.source, IsLieExponential G z (e z)) →
    ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I),
    (∀ᶠ y in 𝓝 (0 : Space H), y ∈ D.rows → ∃ c, SourceAt D e T y c) →
    (∀ y ∈ D.rows, ∀ x, ∀ g : rationalPoints G, D.Δ y (g • x) = D.Δ y x) ∧
    ∀ᶠ y in 𝓝 (0 : Space H), ∀ r : OrdinaryRow K D, r.y = y →
      ∀ c, SourceAt D e T y c →
      (Nonempty (T.Rep c) → ∃ x, D.image y x) →
      (∀ b b', T.rep c b ∈ groupClass G (T.rep c b')) →
      (∀ b b' (v : rationalPoints G), v⁻¹ * T.rep c b * v = T.rep c b' → b = b') →
      (∀ b, ∃ k : HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id _) (T.rep c b)),
        T.centralizerMeasure (T.rep c b) = k.haar) →
      ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (hp : LieTrace.Converges P),
        CompactNormalized P.measures →
        Fiber T e c (rows P hp (ordinarySource K D) (fun i a => hr i.y i.mem _ (i.X.reps.mem a)) r)

end Langlands.Endoscopy.Tempered
