import Langlands.Ngo.KappaLieIntegral
import Langlands.Ngo.Nonstandard.LocalPair
import Langlands.Ngo.CameralTorusTransfer
import Langlands.Ngo.Local.GeometricResultant
import Langlands.Ngo.CameralTwistedComparison
import Langlands.Endoscopy.LocalDuality.KappaCharacter

/-! # The ordinary fundamental lemma for Lie algebras -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Opposite MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.LocalDuality
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
  {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
  {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
  {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
  {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}

attribute [local instance] PinnedOrbit.affine

/-- The basepoint is the descended Kostant section. Compare the two inclusions of the
cameral torus into the actual generic group, using the model identification. -/
structure KostantOrbit (P : PinnedOrbit (A := D) A (J := J) s) where
  ε : toralBase k P.p.rootDatum ⟶ vectorScheme P.G
  pair : KostantPair P.p P.e A (τ := P.p.basedRootDatumAutLift.comp P.β) P.B P.V P.V' P.U P.χ ε
  characteristic : pair.pair.characteristic = P.differential.hom ≫ P.characteristic
  point : s.modelPoint = c ≫ pair.pair.sectionMap ≫ P.differential.hom
  evaluation : Cameral.Evaluation A pair.centralizer
  normalized : pair.IsCameralEvaluation evaluation
  torus : (baseChange c.left).obj pair.centralizer ≅ J.group.toGrp
  coordinates : evaluation.MatchesTorus c J torus
  inclusion :
    (s.centralizer.hom ≫ fibreInclusion s.lie.adjointAction s.point ≫
      (baseChangeIdIso s.G).hom ≫ s.model.genericIso.inv).hom.hom.left ≫
      Limits.pullback.fst s.model.group.X.hom (Spec.algebraMap ↥𝒪[F] F) =
    torus.inv.hom.hom.left ≫ Limits.pullback.fst pair.centralizer.X.hom c.left ≫
      (fibreInclusion P.U.adjointAction pair.pair.sectionMap).hom.hom.left ≫
      Limits.pullback.fst P.B.bundle.X.hom A.base.bundle.hom ≫ P.model.hom.hom.hom.left

end

/-- Endoscopic data on the disc and the two integral Lie models at an integral
endoscopic parameter with regular semisimple image on the generic fibre. -/
structure OrdinaryPair where
  k : Type u
  [baseField : Field k]
  [finite : Finite k]
  F : Type u
  [field : Field F]
  [valuation : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  [algebra : Algebra k ↥𝒪[F]]
  disc : ↥𝒪[F] ≃ₐ[k] PowerSeries k
  D : BasedDatum.{i,u,y}
  good : GoodCharacteristic k D.base
  ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)
  d : TorsorDatum D ρ
  E : d.Associated
  A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype
  B : ToralTwist (Spec.algebraMap k ↥𝒪[F]) E.Q (basedAutomorphisms d.H.datum d.H.base).subtype
  W : A.Weyl
  V : B.Weyl
  ν : B.base.bundle ⟶ A.base.bundle
  transfer : d.IsTransfer E A B ν
  section₀ : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ B.base.bundle
  c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ B.base.bundle
  generic : c.left = Spec.algebraMap ↥𝒪[F] F ≫ section₀.left
  reg : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤
  J : CameralTorus W (c ≫ ν)
  K : CameralTorus V c
  s : ReductiveLieOrbit J.group
  t : ReductiveLieOrbit K.group
  left : PinnedOrbit (A := D) A (J := J) s
  right : PinnedOrbit (A := d.H) B (J := K) t
  ambient : KostantOrbit left
  endoscopic : KostantOrbit right

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType finite_weylGroup

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩

theorem framed : Cameral.IsFramedTransfer (kappaRootSubdatum P.D P.d.κ)
    P.A P.B P.d.overG P.E.overH P.ν :=
  TorsorDatum.IsTransfer.framed (d := P.d) (E := P.E) (A := P.A) (B := P.B) P.transfer

/-- A choice of an endoscopic cameral lift with a frame of the reducing torsor.
The ambient chart uses the transfer of this same lift. -/
abbrev Lift := Cameral.Frame P.B P.E.overH
  (parameter P.c (Over.mk (algebraBaseMap P.F P.s.L)))

def ambientFrame (p : P.Lift) : Cameral.Frame P.A P.d.overG
    (parameter (P.c ≫ P.ν) (Over.mk (algebraBaseMap P.F P.s.L))) :=
  p.transfer P.framed (Category.assoc _ _ _)

/-- The local duality character in the chart at the transferred lift. -/
def HasCharacter (χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ) : Prop :=
  ∃ (p : P.Lift) (L : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
    (P.ambientFrame p).outer.s (P.ambientFrame p).toLift),
    IsKappaCharacter P.F P.s.L P.J.group L.cochar P.d.κ χ

/-- Scalar extension of the chosen integral coordinate to the geometric disc. -/
def geometricDisc : Spec (.of (PowerSeries (AlgebraicClosure P.k))) ⟶ Spec (.of ↥𝒪[P.F]) :=
  Local.discCoefficientExtensionMap P.k (AlgebraicClosure P.k) ≫
    Spec.map (CommRingCat.ofHom P.disc.toRingEquiv.toRingHom)

theorem geometricDisc_over : P.geometricDisc ≫ Spec.algebraMap P.k ↥𝒪[P.F] =
    Spec.algebraMap P.k (PowerSeries (AlgebraicClosure P.k)) := by
  apply Local.discCoefficientExtensionMap_over
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext P.disc.commutes))

/-- Pull back the equation of §1.10.3 in a common frame on the geometric disc. -/
def resultant (a : P.d.P.F.obj (op (Over.mk P.geometricDisc))) {T : Finset P.D.X}
    (h : IsComplementaryHalf P.D.datum P.d.H.datum T) :
    PowerSeries (AlgebraicClosure P.k) :=
  let c₀ := (Over.homMk P.geometricDisc (Category.comp_id _) :
    Over.mk P.geometricDisc ⟶ Over.mk (𝟙 _)) ≫ P.section₀
  Local.discResultant (X := P.D.X) (Y := P.D.Y) (I := P.D.I) (G := P.D.datum)
    (H := kappaRootDatum P.D P.d.κ) a c₀ P.geometricDisc_over
    (kappaRootSubdatum P.D P.d.κ) P.E.overH h

/-- Match the Haar measures by the isomorphism of Lemma 1.9.2. -/
def Matching (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) : Prop :=
  letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
  letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
  letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
  ∃ i : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K i.hom ∧
    Measure.map (rationalPoints.map i.hom) dt = du

/-- The comparison for the two unit tests, with arbitrary centralizer Haar measure. -/
def Comparison : Prop :=
  letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
  letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
  letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
  ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
    P.Matching dt du → ∀ χ, P.HasCharacter χ →
    ∀ (a : P.d.P.F.obj (op (Over.mk P.geometricDisc))) {T : Finset P.D.X}
      (h : IsComplementaryHalf P.D.datum P.d.H.datum T),
    kappaLieIntegral P.s dt χ =
      (Nat.card P.k : ℂ) ^ (P.resultant a h).order.toNat * P.t.orbital du

end OrdinaryPair

/-- Ngô, Theorem 1.11.1, for the Lie algebras of unramified endoscopic groups. -/
def OrdinaryStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, P.Comparison

end Langlands.Ngo
