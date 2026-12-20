import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # Evaluation of the rational class integral using the covering cells -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {X₀ : Cv.Representatives.{u,v,w,k}}
  {m : ∀ c, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image c))}
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,u,e,l} F} {q : Q.L.rows.regular}
  (N : W.Measures X₀ m) (S : SurvivingClasses Q q J) (δ : A.faceIndices → X₀.I → ℂ)
  (B₀ : Alignment X₀ (Q := Q) (J := J)) (y : Fin n) (x : J y)

local instance centralizerFinite : LocallyOfFiniteType P.D.X.hom := by
  have : Smooth P.D.X.hom := by unfold CentralizerPoint.D; infer_instance
  infer_instance

local instance centralizerTopGroup : IsTopologicalGroup (rationalPoints P.D) :=
  rationalPoint_isTopologicalGroup F P.D

local instance centralizerMeasurable : MeasurableSpace (rationalPoints P.D) := borel _
local instance centralizerBorel : BorelSpace (rationalPoints P.D) := ⟨rfl⟩

/-- Data about the original group point, its Jordan Lie vector, the
Levi orbit and the Haar normalization at the given rational class. -/
structure ClassPoint where
  original : (N.descent S δ B₀).UnitData ⟨y,x⟩
  realizes : original.Realizes
  ambient : rationalPoints G ≃ₜ* Q.R.G
  level : original.U.K.comap ambient.toMonoidHom = U.K
  Y : Space P.D
  regular : RegularTorus Y
  nilpotent : IsTopNilpotent P.D Y
  stabilizer_eq : S.moved ⟨y,x⟩ = (stabilizer (rationalPoints P.D) Y).map
    (ambient.toMonoidHom.comp (rationalPoints.map P.incl))
  orbit : OrbitMeasure (groupHaar C.model) (stabilizer (rationalPoints P.D) Y)
  push : original.moved.dh.map Subtype.val = orbit.dh.map
    (fun t : stabilizer (rationalPoints P.D) Y => ambient (rationalPoints.map P.incl t))
  support : ∀ g, original.U.test Q.R.space (Q.R.space.conj g (S.ϕ ⟨y,x⟩)) ≠ 0 →
    ∃ t : rationalPoints P.D, ∃ κ ∈ original.U.K, g = ambient (rationalPoints.map P.incl t) * κ
  test : ∀ t, original.U.test Q.R.space
    (Q.R.space.conj (ambient (rationalPoints.map P.incl t)) (S.ϕ ⟨y,x⟩)) =
      unitTest (lattice C.model) (t⁻¹ • Y)
  discriminant : twistedDiscriminantFactor F original.σ = lieDiscriminantFactor F Y
  weight : ∀ t, Z.weight t = original.weight (ambient (rationalPoints.map P.incl t))
  r : (B₀.R y).R →* rationalPoints P.D
  incl : (ambient.toMonoidHom.comp (rationalPoints.map P.incl)).comp r = (B₀.R y).incl
  normal : (rationalPoints.map (Cv.πD ≫ Cv.d)).range.Normal
  trivial : ∀ h, B₀.ω (ambient (rationalPoints.map P.incl (rationalPoints.map (Cv.πD ≫ Cv.d) h))) = 1
  le : stabilizer (rationalPoints P.D) Y ≤ r.range
  comap : (stabilizer (rationalPoints P.D) Y).comap r = stabilizer (B₀.R y).R ((B₀.R y).X x)
  image : (B₀.R y).π.range = (rationalPoints.map (Cv.πD ≫ Cv.d)).range.comap r
  generates : GeneratesModuloCover (rationalPoints.map (Cv.πD ≫ Cv.d)) r.range
  lifts : Lifts B₀ y x r Y
  normalization : ∀ c : (B₀.R y).orbit x,
    NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map (Cv.πD ≫ Cv.d))
      (stabilizer (rationalPoints P.D) Y)
      (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c)))
      (RefinedUnit.rep r (B₀.R y).π ((B₀.R y).X x) c).val orbit.ν (m (label B₀ y x c)).ν

namespace ClassPoint

variable {N S δ B₀ y x} (R : N.ClassPoint S δ B₀ y x)

abbrev embed := R.ambient.toMonoidHom.comp (rationalPoints.map P.incl)

theorem closed : IsClosedEmbedding R.embed :=
  R.ambient.toHomeomorph.isClosedEmbedding.comp P.closed_embedding

theorem mass : groupHaar C.model (R.original.U.K.comap R.embed : Set (rationalPoints P.D)) = 1 := by
  change groupHaar C.model ((R.original.U.K.comap R.ambient.toMonoidHom).comap
    (rationalPoints.map P.incl) : Set (rationalPoints P.D)) = 1
  rw [R.level, C.level, groupHaar_self]

theorem integrable (hc : ToralOrbitClosedStatement.{u}) :
    Integrable (fun z => orbitFunction (rationalPoints P.D) R.Y (unitTest (lattice C.model)) z *
      restrictedWeight R.embed R.stabilizer_eq B₀.ω R.original.moved_trivial R.original.weight
        (fun h => R.original.left _ (ClassDescent.UnitData.moved_mem h)) z) R.orbit.ν := by
  have : CharZero F := T.charZero
  apply R.regular.integrable C.model Cv.isCover.isConnectedReductive C.reductive hc R.orbit
  exact locallyConstant_restrictedWeight _ R.closed.continuous _ _ _ _ _ R.original.U.K
    R.original.U.isOpen R.original.unit R.original.right

variable [∀ y, Fintype (J y)] [IsAffineHom M.X.hom]
  (hf : CellFaceStatement.{u,w',w',k}) (hc : ToralOrbitClosedStatement.{u})
  (hp : CoverLieProjectionStatement.{u})
  (hi : ClassIntegralStatement.{a,b,d,u,e,l,s,u,u,w',w',k,w',u,u,u,u,u,u,u,u})

include R hf hc hp hi in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The integral at one rational representative, with the class on the
cover and all of its faces evaluated using the common representatives. -/
theorem term (hq : Q.Comparison) :
    (N.descent S δ B₀).integral ⟨y,x⟩ =
      ∑ c : (B₀.R y).orbit x, (B₀.ω ((B₀.R y).transporter x c) : ℂ) *
        ∑ t, ((N.family δ).W t).scalar * ((N.family δ).W t).D.term
          ((N.family δ).W t).m (label B₀ y x c) := by
  have : CharZero F := T.charZero
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T2Space (rationalPoints P.D) := rationalPoint_t2Space F P.D
  have : LocallyCompactSpace (rationalPoints P.D) := rationalPoint_locallyCompactSpace F P.D
  have : SecondCountableTopology (rationalPoints P.D) := rationalPoint_secondCountableTopology F P.D
  have : T2Space (rationalPoints Cv.cover) := rationalPoint_t2Space F Cv.cover
  have : LocallyCompactSpace (rationalPoints Cv.cover) := rationalPoint_locallyCompactSpace F Cv.cover
  have : SecondCountableTopology (rationalPoints Cv.cover) :=
    rationalPoint_secondCountableTopology F Cv.cover
  have : Smooth Cv.cover.X.hom := Cv.group.smooth
  have : FiniteDimensional F (Space Cv.cover) := Lie.finite_lieKernel_of_smooth Cv.cover
  obtain ⟨p, hproj⟩ := D.exists_projection hp
  obtain ⟨faces, hfaces⟩ := N.class_faces S δ B₀ hf hc y x
  refine hi (N.descent S δ B₀) y x hq (G := rationalPoints P.D) (V := Space P.D)
    (H := rationalPoints Cv.cover) (Y := Space Cv.cover) ?_
  exact {
    A := R.original
    realizes := R.realizes
    e := R.embed
    closed := R.closed
    X := R.Y
    k := lattice C.model
    stabilizer_eq := R.stabilizer_eq
    dg := groupHaar C.model
    haar := by unfold groupHaar; infer_instance
    m := R.orbit
    mass := R.mass
    push := R.push
    support := R.support
    test := R.test
    integrable := R.integrable hc
    r := R.r
    incl := R.incl
    J := rationalPoints.map (Cv.πD ≫ Cv.d)
    normal := R.normal
    continuous := continuous_rationalPointMap F (Cv.πD ≫ Cv.d).hom.hom
    trivial := R.trivial
    le := R.le
    comap := R.comap
    image := R.image
    generates := R.generates
    pr := p
    equivariant := hproj.equivariant
    injective := hproj.injOn R.Y
    lat := lattice D.S
    lattice := hproj.orbit_unit R.nilpotent
    z := fun c => X₀.image (label B₀ y x c)
    point := chart_point B₀ y x R.r R.Y hproj R.lifts
    disc := fun c => R.discriminant.trans (chart_discriminant B₀ y x R.r R.Y hproj R.lifts c)
    ν := fun c => (m (label B₀ y x c)).ν
    normalization := R.normalization
    faces := faces
    height := fun c h => (hfaces c h).trans (R.weight _)
  }

include hf hc hp hi in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
/-- The same faces and the same indexing work for the entire family. -/
theorem expansion (hq : Q.Comparison) (pts : ∀ y x, N.ClassPoint S δ B₀ y x) :
    (N.descent S δ B₀).IntegralExpansion :=
  fun y x => (pts y x).term hf hc hp hi hq

end ClassPoint
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
