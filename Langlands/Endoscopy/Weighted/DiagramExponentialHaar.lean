import Langlands.Endoscopy.Weighted.DiagramOrbitMeasure
import Langlands.Endoscopy.Weighted.ExponentialHaarTransport
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

/-! # Exponential normalization of the matching-frame measures -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie
open private RationalLie.TorusChart.lie_top from Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace DiagramNormInverse
variable {S U W : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom] [IsAffineHom W.toGrp.X.hom]
  {β : Aut S.toGrp} {n : ℕ} {w : W.toGrp ⟶ S.toGrp} {π : S.toGrp ⟶ U.toGrp}
  (N : DiagramNormInverse β n w π)

/-- The inverse differential with the local field vector space topologies. -/
def inverseChart : Space U.toGrp ≃ₜ+ Space W.toGrp := by
  have : IsModuleTopology F (Space U.toGrp) := ⟨rfl⟩
  have : IsModuleTopology F (Space W.toGrp) := ⟨rfl⟩
  exact { N.j.toAddEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap N.j.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap N.j.symm.toLinearMap }

variable [IsAffine W.X.left] [IsAffine U.X.left]
  [LocallyOfFiniteType W.toGrp.X.hom] [LocallyOfFiniteType U.toGrp.X.hom]

/-- The two exponential graphs, with the quotient Lie measure pushed
to the fixed Lie algebra by the inverse differential. -/
def ExponentialHaar (dw : pointMeasure W) (du : pointMeasure U) : Prop :=
  ∃ (l : SubgroupExp (Space W.toGrp) (rationalPoints W.toGrp))
    (r : SubgroupExp (Space U.toGrp) (rationalPoints U.toGrp)),
    (∀ x ∈ l.src, IsLieExponential W.toGrp x (l.f x)) ∧
    (∀ y ∈ r.src, IsLieExponential U.toGrp y (r.f y)) ∧
    Nonempty (l.Transport r (rationalPoints.map (w ≫ π)) N.inverseChart dw du)

theorem exponentialHaar_iff (hw : IsTorus W.toGrp) (hu : IsTorus U.toGrp)
    (dw : pointMeasure W) (du : pointMeasure U) (hw' : dw.IsHaarMeasure)
    (hu' : du.IsHaarMeasure) :
    N.ExponentialHaar dw du ↔ MatchesHaar (rationalPoints.map (w ≫ π)) dw du := by
  have : Smooth W.toGrp.X.hom := hw.smooth
  have : Smooth U.toGrp.X.hom := hu.smooth
  let : T2Space (rationalPoints W.toGrp) := rationalPoint_t2Space F W.toGrp
  let : T2Space (rationalPoints U.toGrp) := rationalPoint_t2Space F U.toGrp
  let : LocallyCompactSpace (rationalPoints W.toGrp) := rationalPoint_locallyCompactSpace F W.toGrp
  let : LocallyCompactSpace (rationalPoints U.toGrp) := rationalPoint_locallyCompactSpace F U.toGrp
  let : SecondCountableTopology (rationalPoints W.toGrp) :=
    rationalPoint_secondCountableTopology F W.toGrp
  have : IsModuleTopology F (Space W.toGrp) := ⟨rfl⟩
  have : IsModuleTopology F (Space U.toGrp) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space W.toGrp) := IsModuleTopology.isTopologicalAddGroup F _
  have : IsTopologicalAddGroup (Space U.toGrp) := IsModuleTopology.isTopologicalAddGroup F _
  obtain ⟨_,_,_⟩ := RationalLie.TorusChart.lie_top W.toGrp
  constructor
  · rintro ⟨l,r,-,-,⟨t⟩⟩
    exact t.compatible (continuous_rationalPointMap F (w ≫ π).hom.hom) hw' hu'
  · intro h
    obtain ⟨l₀, h₀⟩ := TorusChart.exists_chart hw
    obtain ⟨l,r,hl,⟨t⟩⟩ := l₀.exists_transport N.inverseChart h
    have he (x) (hx : x ∈ l.src) : IsLieExponential W.toGrp x (l.f x) := by
      rw [(hl x hx).2]
      exact h₀ x (hl x hx).1
    refine ⟨l,r,he,fun y hy => ?_,⟨t⟩⟩
    rw [t.square y hy]
    have hm := (he _ ((t.domain y).mp hy)).map (w ≫ π)
    rw [← N.forward] at hm
    change IsLieExponential U.toGrp (N.j.symm (N.j y)) _ at hm
    rwa [N.j.symm_apply_apply] at hm

end DiagramNormInverse

namespace Unramified.FrameCentralizers
open CharZeroLocalField GaloisPointComparison CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts CommonTwists
attribute [local instance] diagramTopology affineGroup twistedLeviTopology
  DiagramFrame.affineS DiagramFrame.affineU DiagramFrame.affineW

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V} {M : RegularTorusHaar F}
  (C : FrameCentralizers M O j T E)

private local instance affU (Q : DiagramFrame D) : IsAffine Q.U.X.left :=
  isAffine_of_isAffineHom Q.U.toGrp.X.hom
private local instance affW (Q : DiagramFrame D) : IsAffine Q.W.X.left :=
  isAffine_of_isAffineHom Q.W.toGrp.X.hom
private local instance ftU (Q : DiagramFrame D) : LocallyOfFiniteType Q.U.toGrp.X.hom := by
  have : Smooth Q.U.toGrp.X.hom := Q.maxU.1.smooth
  infer_instance
private local instance ftW (Q : DiagramFrame D) : LocallyOfFiniteType Q.W.toGrp.X.hom := by
  have : Smooth Q.W.toGrp.X.hom := Q.torus.smooth
  infer_instance

/-- The measure used by `orbit` is uniquely characterized by the Lie
prescription, for every norm inverse in the frame. -/
theorem exponential_iff {n : ℕ} (N : DiagramNormInverse C.Q.β n C.Q.w C.Q.π)
    (dw : pointMeasure C.Q.W) (hw : dw.IsHaarMeasure) :
    N.ExponentialHaar dw C.du ↔ dw = C.dw := by
  rw [N.exponentialHaar_iff C.Q.torus C.Q.maxU.1 dw C.du hw C.haarU]
  exact ⟨fun h => (C.Q.haar_transport O C.du C.haarU).1.unique h C.compatible,
    fun h => h.symm ▸ C.compatible⟩

theorem exponential :
    ∃ (n : ℕ) (_ : 0 < n) (_ : (residueChar F).Coprime n) (_ : C.Q.β ^ n = 1)
      (N : DiagramNormInverse C.Q.β n C.Q.w C.Q.π), N.ExponentialHaar C.dw C.du := by
  obtain ⟨n, hn, hp, hθ⟩ := O.tame
  have hβ := DiagramRemovalProof.pow_eq_one_of_restrict C.Q.f C.Q.s₀ C.Q.maxS₀.2.1
    D.θ C.Q.β C.Q.restrict hθ
  obtain ⟨N⟩ := diagramFixedIsogeny C.Q.maxS.1 C.Q.maxU.1 C.Q.torus C.Q.β n hn hβ
    C.Q.w C.Q.π C.Q.fixed C.Q.quotient
  exact ⟨n,hn,hp,hβ,N,(C.exponential_iff N C.dw C.compatible.1).mpr rfl⟩

end Unramified.FrameCentralizers
end Langlands.Endoscopy.Weighted
