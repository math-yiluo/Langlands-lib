import Langlands.Endoscopy.Weighted.MatchedLieTransport
import Langlands.Endoscopy.Weighted.CoverOriginal

/-! # Pinned comparison at the common centralizer representatives -/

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
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

/-- The identification of the common covering Levi with the pinned
    group is a group scheme isomorphism, shared by all faces. -/
structure PinnedAlignment (S : SurvivingClasses Q q J) (B₀ : Alignment X₀ (Q := Q) (J := J))
    (Δ : PinnedLieTarget M₀ Y₀ T₀) where
  iso : Cv.leviSc ≅ M₀.group
  group : ∀ y, (B₀.R y).S ≃* rationalPoints Cv.leviSc
  action : ∀ y (g : (B₀.R y).S) v, B₀.incl y ((B₀.R y).π g • v) = group y g • B₀.incl y v
  matched : ∀ y, MatchedExpansion S y (B₀.R y) (B₀.levi y)
  transport : ∀ y, LieOrbitFactor.Transport (matched y).E.orbit Δ.orbit
  character : ∀ y, Δ.CharacterTransport (matched y).E (transport y)
  compatible : ∀ y v, (extend (SeparableClosure F) M₀.group
    (Lie.targetMapLieHom iso.hom F (B₀.incl y v))).val = (transport y).point ((matched y).f v)
  restriction : B₀.ω.comp Q.M.subtype = Q.L.ω
  neutral : Q.L.NeutralConjugacy

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

def vector : Space Cv.leviSc ↪ Space M₀.group where
  toFun := Lie.targetMapLieHom R.iso.hom F
  inj' := by
    have : IsIso R.iso.hom.hom.hom := (Grp.forget _).map_isIso R.iso.hom
    exact Lie.targetMapLinear_injective R.iso.hom F

def factor (c : X₀.I) := Δ.orbit.rationalFactor (R.vector (X₀.point c))

/-- Retain the index and all embeddings, putting the computed scalar
    on each twist. -/
def aligned : Alignment X₀ (Q := Q) (J := J) :=
  { B₀ with κ := fun y => (R.matched y).scalar * (R.matched y).E.orbit.base / Δ.orbit.base }

variable (N : W.Measures X₀ m)

abbrev descent := N.descent S (fun _ => R.factor) R.aligned

/-- The inverse on the image of a face embedding reads the point of
    the integral in the same coordinates as the Lie factor. -/
def comparison : (R.descent N).MatchedFamily Δ where
  coords y := {
    group := (R.group y).trans (rationalPoints.mapEquiv R.iso)
    vector := (B₀.incl y).trans R.vector
    equivariant := by
      intro g v
      change (B₀.R y).S at g
      change (B₀.R y).W at v
      change Lie.targetMapLieHom R.iso.hom F (B₀.incl y ((B₀.R y).π g • v)) =
        rationalPoints.map R.iso.hom (R.group y g) • Lie.targetMapLieHom R.iso.hom F (B₀.incl y v)
      rw [R.action, LeviDescentActual.smul_targetMapLieHom] }
  matched := R.matched
  transport := R.transport
  character := R.character
  extend_eq := R.compatible
  read t := Function.extend (Z.cell t).lieEmbedding R.vector (fun _ => 0)
  read_embed y t v := (Z.cell t).lieEmbedding.injective.extend_apply _ _ (B₀.incl y v)
  restriction := R.restriction
  neutral := R.neutral

theorem read_point (t : A.faceIndices) (c : X₀.I) :
    (R.comparison N).read t (((N.family (fun _ => R.factor)).W t).D.point c) =
      R.vector (X₀.point c) :=
  (Z.cell t).lieEmbedding.injective.extend_apply R.vector (fun _ => 0) (X₀.point c)

theorem expansion : (R.descent N).FactorExpansion := by
  intro y x t l
  change (R.descent N).factor ⟨y,x⟩ * _ = (R.aligned.κ y : ℂ) *
    Δ.orbit.rationalFactor (R.vector (X₀.point (B₀.index y ⟨x,t⟩)))
  rw [B₀.point]
  exact (R.comparison N).pointwise y x t

variable {R₀ : MatchedRoots F} (E₀ : MatchedPinning R₀)

/-- The root and pinning comparisons are independent of the chosen
    measures and of the heights on the faces. -/
structure Normalization (y : Fin n) where
  roots : Δ.RootTransport (R.matched y).R
  pin : LieSplitting.PinningChange (R.matched y).E.p Δ.Z.splitting (R.transport y)
  target : Q.L.q q.val ∈ (Q.L.U.target.extension (R.matched y).o').coset
  source : Q.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
    (Q.L.U.source.extension (R.matched y).o).coset
  relative : (R.matched y).E.relative = E₀.relative

variable {E₀}

theorem scalar_one (hF : E₀.FrobeniusTest) (y : Fin n) (h : R.Normalization E₀ y) :
    R.aligned.κ y = 1 := by
  have hb := h.roots.base_eq (R.matched y).E (R.transport y)
    ((R.character y).pulls (R.matched y).characters.restriction) h.pin
  have hs := (R.matched y).scalar_one ⟨h.target, h.source, h.relative.trans (E₀.relative_one hF)⟩
  change (R.matched y).scalar * (R.matched y).E.orbit.base / Δ.orbit.base = 1
  rw [hb, hs, mul_div_cancel_right]

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)] {V : TwistedUnit Q.R.space}

include R in
/-- The quotient measures of the integral comparison work simultaneously
    for the general multipliers and for the normalized comparison. -/
theorem original (hc : ToralOrbitClosedStatement.{0})
    (hp : CoverLieProjectionStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (B₁ : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (E y) (B₁ y x)) (K : ∀ y x, Level (Y y x))
    (hag : ClassChart.Agrees B₁)
    (ev : ∀ y x (O : OrbitPair S (E y) (B₁ y x)), (K y x).Evaluation Z O) :
    ∃ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
        (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized B₁ m ∧ (R.descent N).IntegralExpansion ∧
      LieDescentRow.Groups (R.descent N).scaled (Q.transferTerm q) ∧
      (∀ {R₀ : MatchedRoots F} (E₀ : MatchedPinning R₀), E₀.FrobeniusTest →
        (∀ y, R.Normalization E₀ y) →
        LieDescentRow.Groups (N.family (fun _ => R.factor)).W (Q.transferTerm q)) := by
  obtain ⟨W, m, N, hm, hJ⟩ := original_expansion hc hp hr ht h hq Z E B₁ Y K hag ev
  have hj : (R.descent N).IntegralExpansion := hJ (fun _ => R.factor)
  obtain ⟨h₁, h₂⟩ := classDescentStatement (R.descent N) hq hj (R.expansion N)
  exact ⟨W, m, N, hm, hj, h₁, fun _ hF H => h₂ (fun y => R.scalar_one hF y (H y))⟩

end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
