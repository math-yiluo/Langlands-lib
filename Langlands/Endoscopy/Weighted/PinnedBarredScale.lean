import Langlands.Endoscopy.Weighted.CoverChartScale
import Langlands.Endoscopy.Weighted.VertexChartScale

/-! # Measured descent using the transported compact volumes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open scoped NNReal

namespace RationalLie
universe u₀
set_option maxRecDepth 4096

private theorem pull_compactUnit {H J : Type*} [Group H] [Group J] [TopologicalSpace H]
    [TopologicalSpace J] [MeasurableSpace H] [MeasurableSpace J] [BorelSpace H] [BorelSpace J]
    {dm : Measure H} {ν : Measure J} (e : H ≃ₜ* J) (h : MeasurePreserving e dm ν)
    (hν : CompactUnit ν) : CompactUnit dm := by
  have hm := hν.map e.symm
  have hg : Measurable (e.symm : J → H) := e.symm.continuous.measurable
  rw [← h.map_eq, Measure.map_map hg h.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id] at hm
  exact hm

variable {F : Type u₀} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

variable {M : IntegralModel ↥𝒪[F] F G}

private theorem unit_orbitAt_smul {z y : Space G} (e : y = z)
    (t : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) (a : ℝ≥0)
    (ht : CompactUnit (a • t.dh)) : CompactUnit (a • (orbitAt e t).dh) := by
  subst z
  exact ht

end RationalLie

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassChart
open scoped NNReal ENNReal

variable {y : Fin n} {x : J y} {R₀ : ∀ x, ClassChart B₀ y x}

omit [CharZero F] in
/-- The same ratio of finite indices normalizes the stabilizer on every face. -/
theorem NormalizedAt.face_mass (h : NormalizedAt R₀ m) (hu : ∀ x, CompactUnit (R₀ x).orbit.dh)
    (N : W.Measures X₀ m) (s : A.faceIndices) (c : X₀.I) :
    0 < unitMass D R₀ c ∧ CompactUnit ((unitMass D R₀ c)⁻¹ • (N.row s).dt c) := by
  obtain ⟨hp, he⟩ := h.divide_unitMass A hu c
  let u := W.image X₀ s c
  have hc : (W.rows X₀ s).Comparison c (N.row s) (orbitAt u (m c)).ν := by
    rw [orbitAt_quotient]
    exact N.comparison s c
  let e := hc.stabilizerEquiv _ (orbitAt u (m c))
  exact ⟨hp, pull_compactUnit e.val (e.property.smul_measure (unitMass D R₀ c)⁻¹)
    (unit_orbitAt_smul u (m c) _ he)⟩

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures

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

/-- The covering mass at an ordinary class label before passing to any face. -/
def coveringMass (R : A.Transfer) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
    (c : A.shifted.Index) : ℝ≥0 :=
  ClassChart.unitMass (X₀ := (R.combined W hn).X₀) (B₀ := (R.combined W hn).B₀) (y := y)
    (R.combined W hn).D (R.combined W hn).R c

/-- At each contributing face the barred stabilizer has the computed
compact mass, and the lattice and vertices are matched geometrically. -/
structure MassCharts where
  mass : ∀ r, (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 → ∀ c : A.shifted.Index,
    CompactUnit ((coveringMass R W hn c)⁻¹ • (C.barredRow r).m.dt (H.classes hn r c))
  charts : ∀ Z : (R.combined W hn).Z.Heights, ∀ r,
    (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 → ∀ c : A.shifted.Index,
      Nonempty (((Z.rows (R.combined W hn).X₀ (H.spaces.faces r)).row).VertexChart
        (C.barredRow r).D c (H.classes hn r c))

variable {H hn}
set_option maxHeartbeats 5400000 in
theorem MassCharts.measured (P : H.MassCharts hn) : H.Measured hn where
  coord := by
    intro Z m₁ N hm r hr c
    let U₁ := R.combined W hn
    let t : U₁.A.faceIndices := H.spaces.faces r
    let F₁ := (N.family (fun _ => U₁.factor)).W t
    have hm' := ClassChart.NormalizedAt.face_mass hm U₁.volume N t
    let χ := (U₁.Z.cell t).χ
    have : T2Space U₀.F := Langlands.BruhatTits.localField_t2Space U₀.F
    let : T2Space F₁.D.G := rationalPoint_t2Space U₀.F (U₁.D.S.cellLevi χ)
    let : SecondCountableTopology F₁.D.G := rationalPoint_secondCountableTopology U₀.F (U₁.D.S.cellLevi χ)
    have hL := dynamicCentralizerReductive U₀.F U₁.Cv.cover U₁.Cv.group (U₁.D.S.genericCocharacter χ)
      (U₁.D.S.cellLevi χ) (U₁.D.S.cellLeviHom χ) (U₁.D.S.cellLeviHom_closed χ)
      (U₁.D.S.isRepresentedBy_cellLeviHom χ)
    let : F₁.D.dg.IsMulRightInvariant := haar_right hL ((U₁.Z.cell t).points U₁.X₀).dl
    obtain ⟨V₁⟩ := P.charts Z r hr c
    exact ⟨LieSumData.VertexChart.matchedCoordinates (A := F₁) (B := C.barredRow r)
      (H.classes hn r) (coveringMass R W hn) (fun i => (hm' i).1) (fun i => (hm' i).2)
      (P.mass r hr) c V₁⟩

end BarredFaces

/-- Compare the transfer with the barred rows using the transported
measures, allowing the compact volumes on the cover to differ from one. -/
theorem matched_groups (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).Transfer)
    (H : ∀ y, (R₁ y).BarredFaces W C) (P : ∀ y, (H y).MassCharts hn) :
    LieDescentRow.Groups C.barredRow (Q.transferTerm q) :=
  barred_groups W hn C A₁ R₁ H (fun y => (P y).measured)

end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
