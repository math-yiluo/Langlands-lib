import Langlands.Endoscopy.Weighted.DiagramFrameHaar
import Langlands.Endoscopy.Weighted.PositiveAmbient
import Langlands.Endoscopy.Weighted.CoverMeasures

/-! # Connected orbital measures induced by a common endoscopic torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal ENNReal
open Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField GaloisPointComparison SimultaneousTransfer
open QuotientIntegration RationalLie CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts CommonTwists

attribute [local instance] diagramTopology affineGroup twistedLeviTopology
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup DiagramFrame.affineU DiagramFrame.affineW
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance torusTop (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left] :
    TopologicalSpace (rationalPoints S.toGrp) := rationalPointTopology F S.X
private local instance torusMeas (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left] :
    MeasurableSpace (rationalPoints S.toGrp) := borel _
private local instance torusBorel (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left] :
    BorelSpace (rationalPoints S.toGrp) := ⟨rfl⟩
private local instance torusGroup (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [LocallyOfFiniteType S.X.hom] :
    IsTopologicalGroup (rationalPoints S.toGrp) := rationalPoint_isTopologicalGroup F S.toGrp

/-- The initial choice on the endoscopic side, before any matching
frame, rational class, or auxiliary group is chosen. -/
structure RegularTorusHaar (F : Type) [Field F] [TopologicalSpace F] where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine S.X.left]
  toral : IsTorus S.toGrp
  ds : pointMeasure S
  [haar : ds.IsHaarMeasure]

namespace RegularTorusHaar
attribute [instance] aff haar
variable (M : RegularTorusHaar F)

def positive : ℝ≥0 :=
  (M.ds (torusPositive M.S M.toral : Set (rationalPoints M.S.toGrp))).toNNReal

theorem mass : M.ds (powerLimitSet (ringChar 𝓀[F]) (rationalPoints M.S.toGrp)) = ↑M.positive := by
  have hc : IsCompact (torusPositive M.S M.toral : Set (rationalPoints M.S.toGrp)) :=
    isCompact_iff_compactSpace.mpr (torusPositive_properties M.S M.toral).2.1.compactSpace
  exact (ENNReal.coe_toNNReal hc.measure_ne_top).symm

theorem pos : 0 < M.positive := by
  apply ENNReal.coe_pos.mp
  rw [← M.mass]
  exact (torusPositive_properties M.S M.toral).1.measure_pos M.ds
    ⟨1, (torusPositive M.S M.toral).one_mem⟩

end RegularTorusHaar

variable [CharZero F] {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B}
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

private local instance affU (Q : DiagramFrame D) : IsAffine Q.U.X.left :=
  isAffine_of_isAffineHom Q.U.toGrp.X.hom
private local instance affW (Q : DiagramFrame D) : IsAffine Q.W.X.left :=
  isAffine_of_isAffineHom Q.W.toGrp.X.hom

/-- The endoscopic torus identifies with the quotient in a frame.
For each class the fixed torus embeds as its connected centralizer. -/
structure FrameCentralizers (M : RegularTorusHaar F) (O : DiagramOrigin Z B)
    (j : P.L.rows.regular) (T : TwistedLeviModel A U m) (E : TwistChart U V) where
  Q : DiagramFrame D
  quotient : rationalPoints M.S.toGrp ≃ₜ* rationalPoints Q.U.toGrp
  i : P.Rep j → (Q.W.toGrp ⟶ D.G)
  closed : ∀ r, IsClosedSubgroup (i r)
  image : ∀ r, (E.ambient.toMonoidHom.comp (rationalPoints.map (i r ≫ m))).range =
    (P.sums j).connected r

namespace FrameCentralizers
variable {M : RegularTorusHaar F} (C : FrameCentralizers M O j T E)

def du : pointMeasure C.Q.U := M.ds.map C.quotient

theorem haarU : C.du.IsHaarMeasure := by
  have : Smooth M.S.toGrp.X.hom := M.toral.smooth
  have : Smooth C.Q.U.toGrp.X.hom := C.Q.maxU.1.smooth
  exact C.quotient.isHaarMeasure_map M.ds

def dw : pointMeasure C.Q.W := (C.Q.haar_transport O C.du C.haarU).1.exists.choose

theorem compatible : MatchesHaar (rationalPoints.map (C.Q.w ≫ C.Q.π)) C.dw C.du :=
  (C.Q.haar_transport O C.du C.haarU).1.exists.choose_spec

theorem mass : C.dw (powerLimitSet (ringChar 𝓀[F]) (rationalPoints C.Q.W.toGrp)) =
    ↑M.positive := by
  have h := ((C.Q.haar_transport O C.du C.haarU).2 C.dw).mp C.compatible
  exact h.2.trans ((powerLimitSet_mass (ringChar 𝓀[F]) C.quotient
    (mG := M.ds) (ν := C.du) rfl).trans M.mass)

def embed (r : P.Rep j) := E.ambient.toMonoidHom.comp (rationalPoints.map (C.i r ≫ m))

theorem embedding (r : P.Rep j) : Topology.IsClosedEmbedding (C.embed r) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion (C.i r ≫ m).hom.hom.left := (C.closed r).comp T.isClosedSubgroup_hom
  exact E.ambient.toHomeomorph.isClosedEmbedding.comp
    (isClosedEmbedding_rationalPointMap F (C.i r ≫ m).hom.hom)

def points (r : P.Rep j) : rationalPoints C.Q.W.toGrp ≃ₜ* (P.sums j).connected r := by
  let f := C.embed r
  have he : f.range = (P.sums j).connected r := C.image r
  let g := f.codRestrict ((P.sums j).connected r) (fun x => he.le ⟨x, rfl⟩)
  have hf := (C.embedding r).isEmbedding
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := he.ge y.property
    exact ⟨x, Subtype.ext hx⟩
  let a := MulEquiv.ofBijective g hg
  refine { a with
    continuous_toFun := hf.continuous.subtype_mk _
    continuous_invFun := ?_ }
  apply hf.continuous_iff.mpr
  have e : f ∘ a.symm = (Subtype.val : (P.sums j).connected r → P.R.G) := by
    funext y
    exact congrArg Subtype.val (a.apply_symm_apply y)
  change Continuous (f ∘ a.symm)
  rw [e]
  exact continuous_subtype_val

include T E in
private theorem ambient_right : P.R.measure.μ.IsMulRightInvariant := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := P.R.measure.haar
  have := E.ambient.symm.isHaarMeasure_map P.R.measure.μ
  have := haar_right T.isConnectedReductive_ambient (P.R.measure.μ.map E.ambient.symm)
  have h := isMulRightInvariant_map E.ambient (P.R.measure.μ.map E.ambient.symm)
  have hf : Measurable E.ambient := E.ambient.continuous.measurable
  have hg : Measurable E.ambient.symm := E.ambient.symm.continuous.measurable
  rwa [Measure.map_map hf hg, show E.ambient ∘ E.ambient.symm = id from
    funext E.ambient.apply_symm_apply, Measure.map_id] at h

/-- The subgroup measure is the actual image of the locally matched
Haar measure. The left quotient carries the corresponding Weil measure. -/
def orbit (r : P.Rep j) : OrbitMeasure P.R.measure.μ ((P.sums j).connected r) := by
  have := P.top.t2
  have := P.top.lc
  have := P.top.sc
  have := P.R.measure.haar
  have := ambient_right (T := T) (E := E)
  let H := (P.sums j).connected r
  have hc : IsClosed (H : Set P.R.G) := by
    rw [show H = (C.embed r).range from (C.image r).symm]
    exact (C.embedding r).isClosed_range
  have : LocallyCompactSpace H := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := hc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : Smooth C.Q.W.toGrp.X.hom := C.Q.torus.smooth
  have := C.compatible.1
  have := haar_right C.Q.torus.isConnectedReductive_of_fieldSplitting C.dw
  have := (C.points r).isHaarMeasure_map C.dw
  have := isMulRightInvariant_map (C.points r) C.dw
  have : P.R.measure.μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (C.dw.map (C.points r)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let h := compatibleMeasureExists H hc P.R.measure.μ (C.dw.map (C.points r))
  exact ⟨hc, C.dw.map (C.points r), h.choose, h.choose_spec⟩

theorem orbit_mass (r : P.Rep j) : (C.orbit r).dh
    (powerLimitSet (ringChar 𝓀[F]) ((P.sums j).connected r)) = ↑M.positive :=
  (powerLimitSet_mass (ringChar 𝓀[F]) (C.points r) (mG := C.dw)
    (ν := (C.orbit r).dh) rfl).trans C.mass

/-- The original integral formula can now be supplied with the quotient
measure already fixed by the endoscopic Haar measure. -/
def ambient (metric : T.AmbientMetric.{0,w,e}) (ω : P.R.G →* ℂˣ)
    (character : AmbientWeight E ω)
    (formula : letI := P.top.topX
      ∀ r (ht : ∀ t : (P.sums j).connected r, ω t = 1)
        (hl : ∀ t : (P.sums j).connected r, ∀ g,
          metric.weight (E.ambient.symm (t.val * g)) = metric.weight (E.ambient.symm g))
        (f : P.R.X → ℂ), IsLocallyConstant f → HasCompactSupport f →
        let φ := twistedIntegrand P.R.space ((P.sums j).δ r) ((P.sums j).connected r)
          ((P.sums j).le_full r) ω ht f (fun g => metric.weight (E.ambient.symm g)) hl
        Integrable φ (C.orbit r).ν ∧ P.R.J P.R.measure.μ f (P.A.eval (P.index j r)) =
          T.discriminantAt (E.space.symm ((P.sums j).δ r)) * ∫ p, φ p ∂(C.orbit r).ν) :
    PositiveAmbient j T E where
  metric := metric
  ω := ω
  character := character
  orbit := C.orbit
  torus := C.Q.W
  toral := C.Q.torus
  points := C.points
  positive := M.positive
  pos := M.pos
  mass := C.orbit_mass
  formula := formula

end FrameCentralizers
end Langlands.Endoscopy.Weighted.Unramified
