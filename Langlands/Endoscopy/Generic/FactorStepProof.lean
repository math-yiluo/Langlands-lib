import Langlands.Endoscopy.Generic.FactorStep
import Langlands.Endoscopy.Generic.FactorCalibrationProof
import Langlands.Endoscopy.Generic.TableInductionProof
import Langlands.Endoscopy.Generic.ClassicalStepProof
import Langlands.Endoscopy.Generic.ProductMultiplicityProof

/-! # Off-identity character values from unit multiplicities on each side -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket
open ECR.Parabolic (TensorRelation)

universe u v w i g r o j b h z e a m p q k l d n s t y

namespace FactorStep
private theorem tableChart_coordinates
    (coord : TableCoordinatesStatement.{u,v,w,i,g,r,o,j,b,h,z,e})
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
    {w' : WhittakerDatum F X.G} (H : TableChart B X w') : ∃ U, H.Realizes U := by
  obtain ⟨x, rfl⟩ := H.key
  obtain ⟨U, hb, ht, hc⟩ := (coord B x X w' H.onto).2 H.β H.measure H.c H.involutive H.fibre
  exact ⟨U, hb, hc, by rw [ht]; intro; rfl⟩

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem splitValue
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) (x : Multiplicative (X.labels w').B)
    (s : A P.I) (hs : ConnectedSign P s)
    (hq : P.family.centralRelations.mkQ s = (X.labels w').q x.toAdd)
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)
    (A : Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} X w' D)
    (ecr : ∀ n, TensorRelation (X.full w') D.datum n)
    (h₀ : P.sArthur = 0) (h₁ : D.split.pos.param.sArthur = 0)
    (h₂ : D.split.neg.param.sArthur = 0)
    (pos : ∀ wp : WhittakerDatum F D.pos.G, UnitMultiplicity wp.U wp.χ D.pos.Q.π)
    (neg : ∀ wn : WhittakerDatum F D.neg.G, UnitMultiplicity wn.U wn.χ D.neg.Q.π) :
    ∑ i, indicator (Nontrivial (functionals w'.U w'.χ (X.Q.π i))) *
      (X.d w').value i (X.equiv w' x) = 1 := by
  let σ := D.tensor.characters D.pos D.neg
  let labels := fun (_ : A.R) (_ : D.pos.Q.I × D.neg.Q.I) (_ : Unit) => (1 : ℂ)
  apply regularTest X.μ (D.pos.μ.prod D.neg.μ) X.Q.characters σ A.M w'.U w'.χ
    (fun r => (A.plus r).U.prod (A.minus r).U)
    (fun r => prodCharacter (A.plus r).χ (A.minus r).χ) A.test labels
    (fun i => (X.d w').value i (X.equiv w' x)) (fun _ => 1)
  · exact fun _ _ => rfl
  · intro r
    obtain ⟨i, hi, hu⟩ := (productMultiplicity _ _ _ _ D.pos.Q.π D.neg.Q.π
      (pos (A.plus r)) (neg (A.minus r))).2
    exact ⟨i, hi, hu, fun _ => rfl⟩
  · intro f f' hM
    obtain ⟨f₀, read, n, t, hm, U, V, _, hu, hv, eval⟩ := A.realize f f' hM
    have eq := splitTrace (X.full w') (X.labels w') x.toAdd s hs hq D.datum
      (D.pos.labels D.pos.w₀) (D.neg.labels D.neg.w₀) h₀ h₁ h₂ f₀ (X.θ f) read
      t (fun b => D.pos.θ (U b)) (fun b => D.neg.θ (V b)) hu hv (ecr n) hm
    simp only [CharacterFamily.weighted, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, one_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · exact Finset.sum_congr rfl (fun y _ => eval y)
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun c => c * X.θ f i) (X.trace w' i x.toAdd).symm

private theorem transportUnit
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
    (x : M) {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P x.val = Q)
    (ht : TemperedBlocks Q) (input : x.val.G.Tempered x.val.ψ → (X.packet x).AllUnit) :
    let R : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S Q := eq ▸ X.packet x
    R.full R.w₀ = (eq ▸ B.packet x.val) ∧ R.AllUnit := by
  cases eq
  exact ⟨X.base x, input ((X.presents x).2.mpr ht)⟩

end FactorStep
open FactorStep

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
/-- Evaluate at a lift of each nonidentity class, then apply the finite
component character calculation for the nonsingleton source. -/
theorem factorStep : FactorStepStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} := by
  intro p₀ _ F W _ _ K B M X x w' ht card src step
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let Z := X.packet x
  apply component (Z.d w').ρ (Z.d w').distinct card
    (fun i => Nontrivial (functionals w'.U w'.χ (Z.Q.π i)))
  intro v hv
  obtain ⟨z, rfl⟩ := (Z.equiv w').surjective v
  have hz : z.toAdd ≠ 0 := by
    intro he
    have : z = 1 := congrArg Multiplicative.ofAdd he
    exact hv (this ▸ map_one _)
  let P := B.P x.val
  let L := Z.labels w'
  have lift := (connectedDistribution.{u,v,w,i,g,max g (r+1),o,b,j,j} P).2.2 L.q L.presents
  obtain ⟨s₀, hs, hq, hn⟩ := lift.1 z.toAdd hz
  obtain ⟨T, C, hp, hm, c₁, c₂, rel, inputs⟩ := step s₀ hs hn
  obtain ⟨A⟩ := (classicalComparison.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,max p q,k,max l d p q}
    (X.side C.pos hp)).1 (X.side C.neg hm)
  let Y := X.factors C hp hm A
  have htw : TwistDimensions B.C := fun η hη _ d => ⟨B.twist_dim η hη d, B.twist_arthur η hη d⟩
  obtain ⟨ht₁, ht₂, h₀, h₁, h₂⟩ := (splitDescent htw P s₀ hn Y.split).2.2.2
    ((X.presents x).2.mp ht)
  obtain ⟨b₁, pos⟩ := transportUnit X ⟨_, hp⟩ C.pos.eq ht₁ c₁
  obtain ⟨b₂, neg⟩ := transportUnit X ⟨_, hm⟩ C.neg.eq ht₂ c₂
  have hd : Y.datum = B.endoscopic C := by
    change (X.side C.pos hp).full (X.side C.pos hp).w₀ = _ at b₁
    change (X.side C.neg hm).full (X.side C.neg hm).w₀ = _ at b₂
    unfold Y Factors.datum TablePackets.factors
    dsimp only
    rw [b₁, b₂]
    rfl
  have tensor : ∀ n, TensorRelation (Z.full w') Y.datum n := by
    rw [hd]
    exact rel.tensorRelation
  obtain ⟨H, J, N, input⟩ := inputs A
  obtain ⟨U, hU⟩ := tableChart_coordinates tableCoordinates H
  obtain ⟨V, hV⟩ := tableChart_coordinates tableCoordinates J
  obtain ⟨R, hR⟩ := tableChart_coordinates tableCoordinates N
  obtain ⟨cmp⟩ := factorCalibration F Z w' Y U V R (input U V R hU hV hR) src
    (fun wp => (pos wp).1) (fun wn => (neg wn).1)
  exact splitValue Z w' z s₀ hs hq Y cmp tensor h₀ h₁ h₂ pos neg

end Langlands.Endoscopy.Generic
