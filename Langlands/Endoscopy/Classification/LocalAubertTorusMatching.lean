import Langlands.Endoscopy.Classification.LocalAubertComponentMatching

/-! The elliptic torus unit in the co-tempered ordered identity. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical MatrixGroups
namespace Langlands.Endoscopy.Classification
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open LocalField Correspondence EllipticSL2 CoTempered PacketTable PacketTable.Orbital
open scoped PointInstances PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a l b m d₀

variable {W : Type u} [Group W] [TopologicalSpace W] {P : StarPlace.{0,u} W}
private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier
attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

namespace PacketTable.Orbital
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {V : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {s : A (B.P x).I}
    {q : B.Choice V.transfer x s}

/-- Coordinates comparing the ordered chart to the two rational orbits
of the elliptic torus in the symplectic plane. -/
structure TorusCoordinates {d : P.F.Carrier} [Fact (¬ IsSquare d)]
    (χ : NontrivialAdditiveCharacter P.F) (t : P.F.Carrierˣ)
    {c : P.F.Carrierˣ} (meas : RegularMeasures d c) (C : Charts P.F.Carrier V q) where
  kind : B.C.kind (B.P x).group = .symplectic
  point : Subsingleton (B.Y.group q.pos.factor.param.group).X
  source : SL(2, P.F.Carrier) ≃ₜ* (B.group x).X
  target : Torus d ≃ₜ* (B.Y.group q.neg.factor.param.group).identity.toSubgroup
  z : C.ord.m.N.rows C.ord.m.E → Torus d
  regular : ∀ δ, (z δ).val.val.im ≠ 0
  classes : ∀ δ, ↥(C.ord.m.reps δ).reps ≃ Bool
  stable : ∀ δ (p : SchwartzBruhat (B.Y.group q.pos.factor.param.group).X)
      (n : SchwartzBruhat (B.Y.group q.neg.factor.param.group).X),
    (C.ord.m.S.tests C.ord.m.conv).orbital δ.val
      (Rational.test C.ord.m.ordinary (C.ord.target p n)) = p 1 * n (target (z δ)).val
  weight : ∀ δ (i : ↥(C.ord.m.reps δ).reps),
    C.ord.m.N.twistRoot * C.ord.m.N.extend C.ord.m.E C.ord.m.A.Δ δ.val i.val.val *
      sqrtDiscriminant C.ord.m.X.α i.val.val = normWeight d (t : P.F.Carrier) *
        factor (residueNormalizedAbsoluteValue P.F.Carrier) (padicLambda d χ) (z δ)
          (orbitRep (z δ) c (classes δ i))
  orbital : ∀ δ (i : ↥(C.ord.m.reps δ).reps) (f : SchwartzBruhat (B.group x).X),
    orbital (rationalTwist C.ord.m.X.α) i.val.val le_rfl (C.ord.m.X.D.full i.val)
      C.ord.m.X.D.ω (C.ord.source f) = orbitValue (meas (z δ) (regular δ))
        (fun y => f (source y)) (classes δ i)

end PacketTable.Orbital

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,max g 1 r,o,a} W} {G : Index (Quadratic W)}
    {U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g 1 r,o,l} G.degree}

/-- A nonzero source test transfers to the unit tensor. The comparison
chart can be specified before obtaining the character formula. -/
theorem ComponentOrbital.torus
    (orb : L.ComponentOrbital.{u,v,w,i,g,r,o,a,0,l,b,m,d₀} G P U)
    (d : P.F.Carrier) [Fact (¬ IsSquare d)] (χ : NontrivialAdditiveCharacter P.F)
    (t : P.F.Carrierˣ)
    [MeasurableSpace (SL(2, P.F.Carrier))] [BorelSpace (SL(2, P.F.Carrier))]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    (dg : Measure (SL(2, P.F.Carrier))) [dg.IsHaarMeasure]
    (dt : Measure (Torus d)) [dt.IsHaarMeasure] :
    ∃ c : P.F.Carrierˣ, c ∉ normSubgroup d ∧ ∃ meas : RegularMeasures d c,
      (∀ z hz, CompatibleOrbits dg dt (meas z hz)) ∧ ∃ φ : SchwartzBruhat (SL(2, P.F.Carrier)),
      φ ≠ 0 ∧ (∃ z : Torus d, ∃ hz : z.val.val.im ≠ 0, orbitalDifference (meas z hz) φ ≠ 0) ∧
      let B := L.table G.extension
      let V := L.transfer G.extension
      let F := U G.extension
      ∀ (ψ : G.Param) (co : G.CoTempered ψ),
        let x := G.key ψ
        ∀ s (q : B.Choice V.transfer x s) (C : Charts P.F.Carrier V q)
          (R : TorusCoordinates (P := P) χ t meas C),
          (∀ f, B.S.Support (B.P x) s f → ∀ h, C.ordMatch f h → (B.endoscopic q).Matches f h) →
          ∃ (f : B.S.Test (B.P x).group) (h : (B.endoscopic q).Tests),
            B.S.Support (B.P x) s f ∧ (∀ y, f.val (R.source y) = φ y) ∧
            (∃ y, f.val y ≠ 0) ∧ (∀ y, B.S.tensor h.1 h.2 (1, (R.target y).val) = 1) ∧
            C.ordMatch f h ∧ (B.endoscopic q).Matches f h ∧
            B.pointProduct (B.endoscopic q) h = B.pointDistribution (B.P x) (B.packet x) s f ∧
            ∃ (hp : q.pos.key.G.degree ≤ G.degree ∧ q.pos.key.G.CoTempered q.pos.key.ψ)
              (hn : q.neg.key.G.degree ≤ G.degree ∧ q.neg.key.G.CoTempered q.neg.key.ψ),
              F.SidePacket q.pos hp ∧ F.SidePacket q.neg hn ∧
              (F.source x le_rfl co).pointSum F.J s f =
                F.pointSideSum q.pos hp h.1 * F.pointSideSum q.neg hn h.2 := by
  obtain ⟨c,hc,meas,hm,φ,hφ,hd,unit⟩ :=
    Charts.torus_unit.{u,v,w,i,g,max g 1 r,o,a} (K := P.F) d χ t dg dt
  refine ⟨c,hc,meas,hm,φ,hφ,hd,?_⟩
  intro B V F ψ co x s q C R eq
  obtain ⟨f,h,hs,hf,hh,hc',_,_⟩ := unit C R.kind R.point R.source R.target R.z R.regular
    R.classes R.stable R.weight R.orbital
  have matchV := eq f hs h hc'
  obtain ⟨J,hj,hp,hn,pos,neg,sum⟩ := (orb.2 ψ co).2.2.2 s q
  have matchJ := (hj.2.1 f hs h).mp matchV
  refine ⟨f,h,hs,hf,?_,hh,hc',matchV,hj.2.2.2.2 f hs h matchJ,
    hp,hn,pos,neg,sum f hs h matchJ⟩
  by_contra! zero
  apply hφ
  ext y
  exact (hf y).symm.trans (zero _)

end LocalSystem
end Langlands.Endoscopy.Classification
