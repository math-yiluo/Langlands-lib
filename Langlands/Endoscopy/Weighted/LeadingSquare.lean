import Langlands.Endoscopy.Weighted.LeadingLeviOrbit
import Langlands.Endoscopy.Weighted.RationalLieStabilizer

/-! # Orbit measures in a square of leading centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Inherited

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {u : Transport T k} {w₀ : ToralPoint D ℚ}

local notation "Ω" => SeparableClosure F

/-- The geometric data for the two leading centralizers before choosing the
measure of the new regular orbit. The vertical arrows are the centralizer
inclusions, and the horizontal arrows are the two Levi inclusions. -/
structure LeadingSquare (o : Y.LeadingInput d Z) (D₀ : Inherited u (S ∩ T) W w₀ e P) where
  j : D₀.C.G ⟶ Y.C.G
  i : D₀.M.G ⟶ Y.M.G
  square : D₀.i ≫ j = i ≫ Y.i
  ambient_closed : IsClosedSubgroup j
  levi_closed : IsClosedSubgroup i
  ambient : (Lie.elementCentralizer Y.C.G (Lie.targetMapLinear Y.i F o.z).toMul).IsRepresentedBy j
  levi : (Lie.elementCentralizer Y.M.G o.z.toMul).IsRepresentedBy i
  h : GeometricLie.Points Ω D₀.M.G
  torus (X : ToralPoint D Ω) : Lie.targetMapLinear i Ω ((D₀.M.rechart h).expand (X, 0)) =
    (Y.M.rechart o.g).expand (X, 0)
  y : RationalLie.Space D₀.M.G
  residual : Lie.targetMapLinear i F y = o.x

namespace LeadingSquare

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩

variable {o : Y.LeadingInput d Z} {D₀ : Inherited u (S ∩ T) W w₀ e P} (L : LeadingSquare o D₀)

/-- The image of the leading centralizer fixes the leading term. -/
theorem fixes (a : rationalPoints D₀.C.G) :
    rationalPoints.map L.j a • Lie.targetMapLinear Y.i F o.z = Lie.targetMapLinear Y.i F o.z := by
  obtain ⟨f, hf⟩ := (RationalLie.stabilizerStatement Y.C.G _).2 L.j L.ambient_closed L.ambient
  rw [← hf]
  exact mem_stabilizer_iff.mp (f a).property

/-- The preimage of the original Levi on rational points is the new Levi. -/
theorem preimage_levi (a : rationalPoints D₀.C.G) :
    rationalPoints.map L.j a ∈ (rationalPoints.map Y.i).range ↔
      a ∈ (rationalPoints.map D₀.i).range := by
  have hcomp (m : rationalPoints D₀.M.G) :
      rationalPoints.map L.j (rationalPoints.map D₀.i m) =
        rationalPoints.map Y.i (rationalPoints.map L.i m) := by
    simp only [rationalPoints.map_apply, Category.assoc]
    exact congrArg (fun f : D₀.M.G ⟶ Y.C.G => m ≫ f.hom.hom) L.square
  constructor
  · rintro ⟨m, hm⟩
    have hmz : m ∈ stabilizer (rationalPoints Y.M.G) o.z := by
      have : Mono Y.i.hom.hom := Y.levi.closed.mono_overHom
      apply mem_stabilizer_iff.mpr
      apply Lie.targetMapLinear_injective Y.i F
      rw [GeometricLie.target_smul, hm]
      exact L.fixes a
    obtain ⟨f, hf⟩ := (RationalLie.stabilizerStatement Y.M.G o.z).2 L.i L.levi_closed L.levi
    obtain ⟨b, hb⟩ := f.surjective ⟨m, hmz⟩
    have hbm : rationalPoints.map L.i b = m := (hf b).symm.trans (congrArg Subtype.val hb)
    have : Mono L.j.hom.hom := L.ambient_closed.mono_overHom
    refine ⟨b, ?_⟩
    apply (cancel_mono L.j.hom.hom).mp
    exact (hcomp b).trans ((congrArg (rationalPoints.map Y.i) hbm).trans hm)
  · rintro ⟨b, rfl⟩
    exact ⟨_, (hcomp b).symm⟩

/-- The ambient stabilizer is precisely the image of the residual stabilizer. -/
def Matches : Prop := stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F (o.z + o.x)) =
    (stabilizer (rationalPoints D₀.C.G) (Lie.targetMapLinear D₀.i F L.y)).map (rationalPoints.map L.j)

variable {L} (hs : L.Matches)

include hs in
theorem stabilizes : stabilizer (rationalPoints D₀.C.G) (Lie.targetMapLinear D₀.i F L.y) ≤
    (rationalPoints.map D₀.i).range := by
  intro a ha
  exact (L.preimage_levi a).mp (o.stabilizes (hs.ge ⟨a,ha,rfl⟩))

include hs in
/-- Use the ambient stabilizer measure to normalize the residual one, then
form the quotient with the Haar measure of the new model. -/
theorem exists_measure :
    ∃ m : OrbitMeasure D₀.base.model (Lie.targetMapLinear D₀.i F L.y),
      o.measure.dt.map Subtype.val = m.dt.map (fun a => rationalPoints.map L.j a.val) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion L.j.hom.hom.left := L.ambient_closed
  have hj := (isClosedEmbedding_rationalPointMap F L.j.hom.hom).isEmbedding
  let f := RationalLie.subgroupEquiv (rationalPoints.map L.j) hj hs.symm
  let dt := o.measure.dt.map f.symm
  have : dt.IsHaarMeasure := f.symm.isHaarMeasure_map o.measure.dt
  have : dt.IsMulRightInvariant := isMulRightInvariant_map f.symm o.measure.dt
  have h : RationalLie.CompactUnit dt := RationalLie.CompactUnit.map o.measure.standard f.symm
  obtain ⟨ν,hν⟩ := RationalLie.quotient_exists D₀.C.redG (RationalLie.groupHaar D₀.base.model)
    (Lie.targetMapLinear D₀.i F L.y) dt
  refine ⟨{ dt := dt, standard := h, ν := ν, compatible := hν }, ?_⟩
  have hm : dt.map f = o.measure.dt := RationalLie.subgroupEquiv_push _ hj hs.symm o.measure.dt
  exact (congrArg (Measure.map Subtype.val) hm.symm).trans
    (Measure.map_map measurable_subtype_coe f.continuous.measurable)

/-- Attach the normalized orbit and the Levi containment to the square. -/
def centralized (hs : L.Matches) : Centralized o u w₀ where
  H := D₀
  j := L.j
  i := L.i
  square := L.square
  ambient_closed := L.ambient_closed
  levi_closed := L.levi_closed
  ambient := L.ambient
  levi := L.levi
  h := L.h
  torus := L.torus
  y := L.y
  residual := L.residual
  stabilizes := stabilizes hs
  measure := (exists_measure hs).choose

include hs in
theorem haar : o.measure.dt.map Subtype.val =
    (centralized hs).measure.dt.map (fun a => rationalPoints.map L.j a.val) :=
  (exists_measure hs).choose_spec

end LeadingSquare
end Langlands.Endoscopy.Weighted.Facet.Inherited
