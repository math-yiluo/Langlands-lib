import Langlands.Endoscopy.Generic.ComparisonFamilies
import Langlands.Endoscopy.Generic.DirectCorollary

/-! # The same factor germ models for principal and ordered tests -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Tempered MeasureTheory Packet ECR ClassicalPacket Filter

open Whittaker Hecke
universe u v w i g r o j b h z e a m p k l n s y

/-- Principal detection on a fixed factor model, without any additional
Whittaker lattice or outer compatibility assumptions. -/
inductive PrincipalOnModel {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (H : TableChart B X X.w₀) {ψ : UnitaryAdditiveCharacter F} {J : Type p} [Fintype J]
    (M : GermModel.{h,j,z,p,l} ψ X.μ X.Q.characters J) : Prop where
  | mk {G : Type g} [Group G] [TopologicalSpace G] (α : G ≃ₜ* (D.gl x).glGroup.X)
      (s : ℕ → Fˣ) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G)
      (limit : Tendsto (fun n => (s n : F)) atTop (𝓝 0))
      (orbital : M.Orbital) (scaled : M.Scaled s U)
      (transfer :
        let R := (tablePrincipalTests B D x α H.β).projected H.projection
        let M₀ : RegularChart X.G M.Y J :=
          ⟨U, fun j => (M.D.regular j).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
        let L := D.gl x
        let T := (BaseChange.twistedDistribution L.glGroup.haar (L.glGroup.model L.rep).representation
          L.rep.property L.extension.toLinearMap).comp (TestFunction.pullback α.symm.toHomeomorph).toLinearMap
        (M₀.projected H.projection).AdjointTests R.Matches ∧
        (M₀.projected H.projection).Detects R.Matches T)

/-- Transport the principal test condition to the parameter of the
ordered factor. A singleton on a trivial group needs no such test. -/
def FactorDetection {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P x = Q)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S Q)
    (H : TableChart B X X.w₀) {ψ : UnitaryAdditiveCharacter F} {J : Type p} [Fintype J]
    (M : GermModel.{h,j,z,p,l} ψ X.μ X.Q.characters J) : Prop := by
  cases eq
  exact (Fintype.card X.Q.I = 1 ∧ Subsingleton X.G) ∨ PrincipalOnModel B D x X H M

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 7000 in
/-- Construct the direct comparison tests using the same ordinary
expansions on the factors for both kinds of transfer. -/
def JointChartStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B₀ : PacketTable.{u,v,w,i,g,r,o} K) {M : Set (Key K)}
    (Y : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B₀ M) (E : B₀.Transfers.{u,v,w,i,g,r,o,a})
    (x : M) (w' : WhittakerDatum F (Y.packet x).G)
    {T₀ : Transfer.{u,v,w,g,max g (r+1),a} B₀.S} {s₀ : A (B₀.P x.val).I}
    (C : B₀.Choice T₀ x.val s₀) (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M)
    (prod : ProductData (Y.side C.pos hp) (Y.side C.neg hn)),
    let X := Y.packet x
    let D := Y.factors C hp hn prod
    ∀ (H : TableChart B₀ X w') (J : TableChart B₀ D.pos D.pos.w₀)
    (L : TableChart B₀ D.neg D.neg.w₀)
    [NonarchimedeanGroup X.G] [NonarchimedeanGroup (D.pos.G × D.neg.G)]
    (ψ : UnitaryAdditiveCharacter F)
    {O : Type m} {R : Type p} {R' : Type p} [Fintype O] [Fintype R] [Fintype R']
    (plus : R → WhittakerDatum F D.pos.G) (minus : R' → WhittakerDatum F D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,p,l} ψ D.neg.μ D.neg.Q.characters R')
    (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
    [ContinuousSMul X.G A.Y] [SMulCommClass X.G F A.Y]
    [ContinuousSMul D.pos.G B.Y] [ContinuousSMul D.neg.G B'.Y]
    [SMulCommClass D.pos.G F B.Y] [SMulCommClass D.neg.G F B'.Y]
    (b₀ b₁ b₂ : ℕ) (f₀ : A.Y → Fin b₀ → F) (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (r₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ),
    (B₀.C.kind (B₀.P x.val).group ≠ .evenO → H.c = .refl _) →
    (B₀.C.kind D.split.pos.param.group ≠ .evenO → J.c = .refl _) →
    (B₀.C.kind D.split.neg.param.group ≠ .evenO → L.c = .refl _) →
    A.Orbital → GermModel.AtOrbit.{h,j,z,m,k,n} A r₀ w'.U w'.χ →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B x (plus x).U (plus x).χ) →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B' x (minus x).U (minus x).χ) →
    A.D.InvariantFiber (G := X.G) f₀ →
    B.D.InvariantFiber (G := D.pos.G) f → B'.D.InvariantFiber (G := D.neg.G) f' →
    A.Symmetry H.c → B.Symmetry J.c → B'.Symmetry L.c →
    forms.Kottwitz → Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    (∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
      letI := t2Space_of_finiteDimensional F B.Y
      letI := t2Space_of_finiteDimensional F B'.Y
      letI : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
      TensorTests.{h,h,j,j,j,m,p,p,k,l,l,y} (F := F) X.μ D.pos.μ D.neg.μ A.e B.e B'.e
        (fun x z => D.transfer.matching _ _ _ D.xi (U.lift x).val (productTest D V N z))
        A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
        T.d.measure (isSelfDualBicharacter_pairingCharacter ψ T.symm T.nondeg) A.D B.D B'.D r₀ Δ) →
    FactorDetection B₀ E C.pos.key C.pos.eq D.pos J B →
    FactorDetection B₀ E C.neg.key C.neg.eq D.neg L B' →
    TablePackets.RepresentativeTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,max l p,p,l,s} Y E x w' C

end Langlands.Endoscopy.Generic
