import Langlands.Endoscopy.Weighted.CommonFace
import Langlands.Geometry.Building.ReductiveModelTorusProof
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal

/-! # A common integral position for the smaller Levi across twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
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

open Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- One maximal torus in the original neutral centralizer, lying in the
image of the rational pinned torus and extending to the hyperspecial model. -/
structure IntegralPosition (A : DiagramUnramifiedAlignment Y S) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  t : torus.toGrp ⟶ n.pin.torus.toGrp
  maximal : IsMaximallySplitMaximalTorus (t ≫ n.pin.inclusion ≫ A.right.hom)
  model : LocalFieldIntegralModel F torus.toGrp
  reductive : IsReductive model.group
  integral : model.Hom Q.point.model (t ≫ n.pin.inclusion ≫ A.right.hom)

namespace IntegralPosition

variable (T : IntegralPosition A) {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  (J : DiagramIntegralTwist Q.point.twist y)

/-- The intersection realizing the source of a corrected transporter may
be presented differently from the original integral centralizer. -/
theorem extends_twist : Nonempty (T.model.Hom J.target
    (T.t ≫ n.pin.inclusion ≫ A.right.hom ≫ J.q.hom)) := by
  obtain ⟨a, ha⟩ := J.first.2.1
  obtain ⟨b, -⟩ := Q.point.intersection.2.1
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  obtain ⟨z⟩ := CentralizerModelReduction.exists_hom_of_isClosedImmersion a _ (T.integral.comp b)
  obtain ⟨c⟩ := J.comparison
  have he : Nonempty (T.model.Hom J.target ((T.t ≫ n.pin.inclusion ≫ A.right.hom) ≫ J.q.hom)) :=
    ⟨z.comp c.toHom⟩
  simpa only [Category.assoc] using he

end IntegralPosition

namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}

/-- Replace only the torus in the ambient model. The same base position
works at every twist, independently of the rational class. -/
theorem exists_positioned (hC : AmbientTwist B₀.levi M₀ E) (T : IntegralPosition A)
    (i : D₀.Twists) : ∃ N : D₀.Attached M₀ E i, N.Fits := by
  obtain ⟨N⟩ := D₀.exists_attached hC i
  let J := D₀.model (D₀.z i)
  let t := T.t ≫ n.pin.inclusion ≫ A.right.hom ≫ J.q.hom
  have ht : IsMaximallySplitMaximalTorus t := by
    simpa only [Category.assoc] using T.maximal.comp_iso J.q
  obtain ⟨z⟩ := T.extends_twist J
  obtain ⟨c, hc⟩ := N.models.levi.2.1
  obtain ⟨_, _, ha, hcent⟩ := N.models.centralizer
  have hD : IsConnectedReductive N.point.D :=
    IsConnectedReductive.of_iso N.models.model.model.genericIso.symm
      (N.models.model.reductive.isConnectedReductive_algebraMap F)
  have hJ : IsConnectedReductive J.H := IsConnectedReductive.of_iso J.q.symm Q.point.red
  have hd := isMaximallySplitMaximalTorus_comp_centralizer ha hcent hD hJ ht
  have : IsCommMonObj T.model.group.X := T.model.isCommMonObj_group
  have hz : IsClosedSubgroup z.hom := (IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus
    J.second.1 ht.1 T.reductive z).1
  let R₀ : CentralizerModel N.point :=
    { torus := T.torus
      t := t ≫ N.models.incl
      maximal := hd
      tM := t ≫ J.j
      inLevi := by rw [Category.assoc t, N.models.square, Category.assoc t]
      model := N.models.model.model
      reductive := N.models.model.reductive
      level := N.models.model.level
      torusModel := T.model
      torusReductive := T.reductive
      torusIntegral := z.comp c }
  have hzc := hz.comp hc
  let L₀ : AmbientTwist.Models J N.point :=
    { model := R₀
      incl := N.models.incl
      t := t
      square := N.models.square
      torus := rfl
      inLevi := rfl
      centralizer := N.models.centralizer
      maximal := ht
      ambient := N.models.ambient
      levi := N.models.levi
      torusLevi := ⟨T.reductive, ⟨z, hz⟩, z.integralPoints_eq_comap hz,
        unramifiedUnit_eq_comap _ _ z hz⟩
      torusAmbient := ⟨T.reductive, ⟨z.comp c, hzc⟩, (z.comp c).integralPoints_eq_comap hzc,
        unramifiedUnit_eq_comap _ _ (z.comp c) hzc⟩ }
  let N' : D₀.Attached M₀ E i := { N with models := L₀ }
  exact ⟨N', N'.fits_of_torus T.t rfl⟩

end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
