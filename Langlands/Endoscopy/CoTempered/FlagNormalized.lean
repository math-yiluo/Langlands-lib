import Langlands.Endoscopy.CoTempered.FlagChamber

/-! # The normalization comparison on rational flags -/

noncomputable section
open MeasureTheory Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r z

namespace Series
variable {G : Type g} [Group G] [TopologicalSpace G] [T2Space G]
  {K : OpenSubgroup G} {S : Type*} (Y : Series.{g,r} S K)

/-- The Levi is the equalizer of the projection and the inclusion into the ambient group. -/
theorem closedLevi : IsClosed (Y.D.M : Set G) := by
  let t : Y.D.P → G := fun p => (Y.D.split.projection p : G)
  have hc : Continuous t := continuous_subtype_val.comp Y.projection
  have he : (Y.D.M : Set G) = Subtype.val '' {p : Y.D.P | t p = (p : G)} := by
    ext x
    constructor
    · intro hx
      let m : Y.D.M := ⟨x,hx⟩
      exact ⟨⟨x,Y.D.split.levi_le hx⟩, congrArg Subtype.val (Y.D.split.projection_levi m),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      change t p = (p : G) at hp
      rw [← hp]
      exact (Y.D.split.projection p).property
  rw [he]
  exact Y.closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hc continuous_subtype_val)

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor
open Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u v w
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (J : H.diagram.upper.Images e)
  {P L U : Subgroup (rationalPoints G)} {O : OuterParabolic P L U} (R : Reflection O)
  [MeasurableSpace U] [BorelSpace U] (ν : Measure U)
  [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram

/-- Construct the comparison from the individual normalizations in one
common chamber. The lower quotient measure and the lower inducing map
are computed from the ordered edge of the rectangle. -/
def comparison
    (hM : J.I.D.M = L) (hN : J.I.D.N = U)
    (hl : (Y).P₀.D.M = R.fine.M) (hu : (Y).P₀.D.N = R.fine.N)
    (hw : J.w.rep = R.w) (hg : D.g = R.w)
    (same : ∀ v, J.left.value v = J.right.value v)
    (hc : R.CompactProjection C.K) (hb : H.base.mass = R.mass C.K ν)
    (clear : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    (reg : J.I.RegularMap (J.I.translate J.w) J.maximal) (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv R.w) s
      let β := X.refinedMultiplier ψ τ (inv R.w) s
      let z := (Y).P₀.χ (exponents X.b e s)
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        ∃ I : StandardIntegral J.w (J.I.twisted s), I.OrbitMass C.K H.base.mass ∧
          ∀ f, (J.maximal s f).1.1 1 = α • (I.weyl f).1.1 1) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X J := by
  letI : MeasurableSpace R.maximalDomain := _root_.borel _
  letI : BorelSpace R.maximalDomain := ⟨rfl⟩
  letI : MeasurableSpace R.refinedDomain := _root_.borel _
  letI : BorelSpace R.refinedDomain := ⟨rfl⟩
  have hclosed : IsClosed (R.fine.M : Set (rationalPoints G)) := by
    rw [← hl]
    exact (Y).P₀.closedLevi
  refine UpperSeries.Images.Comparison.ofStandard J R ν ψ τ inv hw hl hclosed clear reg x ?_
  let := O.closedRadical.locallyCompactSpace
  let : SecondCountableTopology U :=
    (_root_.Topology.IsEmbedding.subtypeVal (p := fun x : rationalPoints G => x ∈ U)).secondCountableTopology
  filter_upwards [initial] with s hs
  dsimp only
  intro hα hβ
  obtain ⟨hz,hs',I,hI,hf⟩ := hs hα hβ
  have horbit := H.bottom_mass ⟨_,hz⟩
  rw [hb] at horbit hI
  exact ⟨_,⟨IntegralDiagram.simultaneous J R s ν hw hg same hc hM hN hl hu hu
    I hI hz horbit hf ((H.bottom_scalar _).trans hs')⟩⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
