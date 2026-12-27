import Langlands.Endoscopy.Weighted.CoverChartIndex
import Langlands.Endoscopy.Weighted.StandardLieChart
import Langlands.Endoscopy.Weighted.PinnedBarredRows

/-! # From integral charts and finite indices to the barred quotient measures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData
open MeasureTheory QuotientIntegration

universe t a b i j k a' b' i' j' k'
variable {F : Type t} [Field F] (D : LieSumData.{t,a,b,i,j,k} F)
  (E : LieSumData.{t,a',b',i',j',k'} F)

/-- Point and integral coordinates, with projected parabolic vertices.
This is independent of the choice of stabilizer and quotient measures. -/
structure VertexChart (c : D.C) (d : E.C) extends D.StandardChart E c d where
  p : D.V ≃ₗ[ℝ] E.V
  volume : E.μ = D.μ.map p
  vertices : ∀ g : D.G, ∃ u, Set.range (E.Y d (Quotient.mk _ (r * group g))) =
      Set.range (fun i => u + p (D.Y c (Quotient.mk _ g) i))

namespace VertexChart
variable {A : LieDescentRow.{t,a,b,i,j,k} F} {B : LieDescentRow.{t,a',b',i',j',k'} F}
  {c : A.D.C} {d : B.D.C} [T2Space A.D.G] [SecondCountableTopology A.D.G]
  [A.D.dg.IsMulRightInvariant]

/-- Derive the target topology and right invariance by transport, and
use the two standard stabilizer normalizations. -/
def coordinates (V : A.D.VertexChart B.D c d) (hm : A.m.Standard) (hn : B.m.Standard) :
    LieDescentRow.Coordinates A B c d := by
  let T := V.toStandardChart
  let : T2Space B.D.G := T.group.symm.toHomeomorph.isEmbedding.t2Space
  let : SecondCountableTopology B.D.G := T.group.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have he := map_haar_of_unit_mul T.group A.D.dg B.D.dg T.unit T.measurable 1
    (by rw [T.source, one_mul]) (by rw [T.target, one_mul])
  have : B.D.dg.IsMulRightInvariant := he ▸ isMulRightInvariant_map T.group A.D.dg
  let Z := T.coordinates hm hn V.p V.volume V.vertices
  exact ⟨Z.group, Z.lie, Z.action, Z.lattice, Z.r, Z.rational, Z.point, Z.E, Z.quotient,
    Z.measure, Z.realMap, Z.volume, Z.vertices⟩

end VertexChart
end Langlands.Endoscopy.Weighted.LieSumData

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
universe u l z a' b' i' j' k'
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {D : DiagramReference U₀.F} {Q : InducedRegular.{a,b,d,0,w',0} U₀.F}
  {G : GroupScheme (Spec (CommRingCat.of U₀.F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor
open scoped GeometricLie

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)

attribute [local instance] finiteTypeUpper
namespace Transfer
variable {A} (R : A.Transfer) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
  {p : ℕ} (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)
variable [Fintype J]
namespace BarredFaces
variable {R W C} (H : R.BarredFaces W C)

/-- Finite stabilizer tests on the original charts and geometric
comparisons for the nonzero faces, before choosing quotient measures. -/
structure IntegralCharts where
  indices : ∀ x c, ((R.combined W hn).R x).originalIndex c =
    ((R.combined W hn).R x).refinedIndex (R.combined W hn).D c
  standard : ∀ r, (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 →
    (C.barredRow r).m.Standard
  charts : ∀ Z : (R.combined W hn).Z.Heights, ∀ r,
    (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 → ∀ c : A.shifted.Index,
      Nonempty (((Z.rows (R.combined W hn).X₀ (H.spaces.faces r)).row).VertexChart
        (C.barredRow r).D c (H.classes hn r c))

variable {H hn}
set_option maxHeartbeats 4600000 in
theorem IntegralCharts.measured (P : H.IntegralCharts hn) : H.Measured hn where
  coord := by
    intro Z m₁ N hm r hr c
    let U₁ := R.combined W hn
    let t : U₁.A.faceIndices := H.spaces.faces r
    let F₁ := (N.family (fun _ => U₁.factor)).W t
    have hs : F₁.m.Standard := (ClassChart.NormalizedAt.standard_iff hm U₁.volume N t).mpr P.indices
    let χ := (U₁.Z.cell t).χ
    have : T2Space U₀.F := Langlands.BruhatTits.localField_t2Space U₀.F
    let : T2Space F₁.D.G := rationalPoint_t2Space U₀.F (U₁.D.S.cellLevi χ)
    let : SecondCountableTopology F₁.D.G := rationalPoint_secondCountableTopology U₀.F (U₁.D.S.cellLevi χ)
    have hL := dynamicCentralizerReductive U₀.F U₁.Cv.cover U₁.Cv.group (U₁.D.S.genericCocharacter χ)
      (U₁.D.S.cellLevi χ) (U₁.D.S.cellLeviHom χ) (U₁.D.S.cellLeviHom_closed χ)
      (U₁.D.S.isRepresentedBy_cellLeviHom χ)
    let : F₁.D.dg.IsMulRightInvariant := haar_right hL ((U₁.Z.cell t).points U₁.X₀).dl
    obtain ⟨V₁⟩ := P.charts Z r hr c
    exact ⟨LieSumData.VertexChart.coordinates (A := F₁) (B := C.barredRow r)
      (c := c) (d := H.classes hn r c) V₁ hs (P.standard r hr)⟩

end BarredFaces

/-- The transfer expansion with the quotient comparison deduced from
finite indices and integral charts on the original and covering groups. -/
theorem integral_groups (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).Transfer)
    (H : ∀ y, (R₁ y).BarredFaces W C) (P : ∀ y, (H y).IntegralCharts hn) :
    LieDescentRow.Groups C.barredRow (Q.transferTerm q) :=
  barred_groups W hn C A₁ R₁ H (fun y => (P y).measured)

end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
