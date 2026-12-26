import Langlands.Endoscopy.Weighted.CommonMeasuredDescent
import Langlands.Endoscopy.Weighted.CommonPinnedPosition

/-! # Simultaneous descent of the twists over one unramified field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme

namespace Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}

namespace Covers
variable {D₀} (C₂ : D₀.Covers M₀ E) (J : D₀.Refined)
open GMFamily MeasureTheory QuotientIntegration MulAction SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology ActionOrbital
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

variable (B₂ : C₂.PinnedFamily) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (R₁ : J.Factors C₁)

/-- Original orbital data in each twist's own ambient centralizer,
with one group character, decomposition, and Lie target. -/
structure Integrals where
  ω : P.R.G →* ℂˣ
  restrict : ω.comp P.M.subtype = P.L.ω
  neutral : P.L.NeutralConjugacy
  exponential : DiagramGeometricExpStatement.{0}
  decomposition : HasExponentialDecomposition M₀ (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)
  regular : ∀ i c, RegularTorus (Lie.targetMapLieHom (C₂.cover i).cv.iR F
    ((C₂.cover i).embed (J.point c)))
  chart : ∀ i q, (C₂.cover i).StandardChart J (regular i) ω R₁.κ q
  level : ∀ i, (C₂.cover i).LevelData ω
  arrangement : ∀ i, CentralizerArrangement.{0,w,m,e} ((C₂.cover i).face.toLevi (C₂.cover i).fits)
  cells : ∀ i, (arrangement i).CoverCells (B₂.torus i)
  evaluate : ∀ i q (O₁ : OrbitPair D₀.family.classes E (chart i q).chart), CompactUnit O₁.original.dh →
    ((C₂.cover i).level J (regular i) ω R₁.κ exponential (chart i) (level i) q).Evaluation (cells i) O₁

namespace Integrals
variable {C₂ J B₂ C₁ R₁} (U₂ : C₂.Integrals J B₂ C₁ R₁)

/-- The transfer factor of the common chart is evaluated on the same
representatives at every twist. -/
def presentation (i : D₀.Twists) : TwistPresentation D₀.family.classes i :=
  (C₂.cover i).pinnedPresentation J (U₂.regular i) C₁ R₁ U₂.ω U₂.restrict U₂.neutral
    U₂.exponential (U₂.chart i) (U₂.level i) U₂.decomposition (U₂.cells i) (U₂.evaluate i)

/-- Equivariance on all the faces of every twist for the very measures
that occur in the group integral expansion. -/
theorem changes (i : D₀.Twists) : (U₂.presentation i).ForMeasures fun _ _ N₂ =>
    ∀ t, (C₂.cover i).PinnedChanges J (U₂.regular i) N₂ C₁ t (B₂.models i).cover (B₂.models i).model := by
  intro W₃ m₃ N₃ hm t
  exact (C₂.cover i).changes_of_normalized J (U₂.regular i) N₃ C₁ t R₁ U₂.ω (U₂.chart i)
    (B₂.models i) hm

/-- Keep all faces separate and sum them with the base scalar of their
twist and the reciprocal of the number of surviving twists. -/
theorem weighted_groups :
    ∃ W₃ : (Σ i, (U₂.arrangement i).faceIndices) → LieDescentRow.{0,0,0,e,e,0} F,
      LieDescentRow.Groups W₃ (P.transferTerm j) ∧
      ∀ i, ∃ (W : (U₂.presentation i).Z.Heights)
        (m : ∀ c, OrbitMeasure (groupHaar (U₂.presentation i).D.S)
          (stabilizer (rationalPoints (U₂.presentation i).Cv.cover) ((U₂.presentation i).X₀.image c)))
        (N : W.Measures (U₂.presentation i).X₀ m),
        ClassChart.NormalizedAt (B₀ := (U₂.presentation i).B₀) (y := i)
          (D := (U₂.presentation i).D) (U₂.presentation i).R m ∧
        ∀ t, W₃ ⟨i,t⟩ = (N.descent D₀.family.classes (fun _ => (U₂.presentation i).factor)
          (U₂.presentation i).B₀).scaled (i,t) := by
  let _ := D₀.family.finite
  let _ : Fintype D₀.Classes := Fintype.ofFinite _
  choose W₄ m₄ N₄ hm hJ hΔ using fun i => (U₂.presentation i).expansion
  let K := fun i => (N₄ i).descent D₀.family.classes (fun _ => (U₂.presentation i).factor)
    (U₂.presentation i).B₀
  let V₃ := fun i (t : (U₂.arrangement i).faceIndices) => (K i).scaled (i,t)
  exact ⟨fun p => V₃ p.1 p.2, D₀.family.classes.groups_sigma (P.comparison unitEvaluation.2.2 movingOrder)
    V₃ (fun i => (K i).scaled_fibres i (hJ i) (hΔ i)), fun i => ⟨W₄ i, m₄ i, N₄ i, hm i, fun _ => rfl⟩⟩

universe z a' b' i' j' k'
variable {Λ : Type z} [Fintype Λ] (B₃ : Λ → LieDescentRow.{0,a',b',i',j',k'} F)

/-- If the prescribed lifts agree, the geometric identifications of
the measured faces give a regrouping with no twist scalar. -/
theorem groups (ha : ∀ i, R₁.AbsoluteData i) (hl : ∀ i, R₁.EqualLifts i)
    (matchRows : ∀ i, (U₂.presentation i).ForMeasures fun _ _ N₂ =>
      ∃ e : Λ ≃ (U₂.arrangement i).faceIndices, ∀ L, Nonempty (LieDescentRow.Identification
        ((N₂.family (fun _ => (U₂.presentation i).factor)).W (e L)) (B₃ L))) :
    LieDescentRow.Groups B₃ (P.transferTerm j) := by
  let _ := D₀.family.finite
  let _ : Fintype D₀.Classes := Fintype.ofFinite _
  exact TwistPresentation.groups B₃ U₂.presentation fun i => ⟨(ha i).one_iff.mpr (hl i), matchRows i⟩

end Integrals
end Covers
end CommonTwists
end Unramified
end Langlands.Endoscopy.Weighted
