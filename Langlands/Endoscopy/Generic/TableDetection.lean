import Langlands.Endoscopy.Generic.PrincipalDetection
import Langlands.Endoscopy.Generic.PrincipalReads
import Langlands.Endoscopy.Generic.OuterExpansion
import Langlands.Endoscopy.Generic.ProductMultiplicity

/-! # Detecting a generic member at a tempered table entry -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a p k q

/-- Bounded transfer to a connected character chart, together with the ordinary
Whittaker data for just the orbit of the specified datum. -/
inductive TableDetection {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) : Prop where
  | mk (H : TableChart B X w') (occ : (X.full w').Occ ≃ (B.packet x).Occ)
      (labels : ∀ d, (X.full w').label d = (B.packet x).label (occ d))
      {G : Type g} [Group G] [TopologicalSpace G] (α : G ≃ₜ* (D.gl x).glGroup.X)
      (ψ : UnitaryAdditiveCharacter F) {J : Type p} [Fintype J]
      (M : GermModel.{h,j,z,p,k} ψ X.μ X.Q.characters J) [ContinuousSMul X.G M.Y]
      (s : ℕ → Fˣ) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G) (j₀ : J)
      (limit : Tendsto (fun n => (s n : F)) atTop (𝓝 0))
      (orbital : M.Orbital) (scaled : M.Scaled s U)
      (outer : B.C.kind (B.P x).group = .evenO → ∃ τ : Module.End ℂ (SchwartzBruhat M.Y),
        OuterCompatible (M.expansion s U) H.c τ)
      (orbit : GermModel.AtOrbit.{h,j,z,p,k,q} M j₀ w'.U w'.χ)
      (transfer :
        let R := (tablePrincipalTests B D x α H.β).projected H.projection
        let M₀ : RegularChart X.G M.Y J :=
          ⟨U, fun j => (M.D.regular j).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
        let L := D.gl x
        let T := (BaseChange.twistedDistribution L.glGroup.haar (L.glGroup.model L.rep).representation
          L.rep.property L.extension.toLinearMap).comp (TestFunction.pullback α.symm.toHomeomorph).toLinearMap
        (M₀.projected H.projection).AdjointTests R.Matches ∧
        (M₀.projected H.projection).Detects R.Matches T)

/-- ECR1 and bounded transfer detect a generic member. For a singleton the
same inputs give total Whittaker multiplicity one and the normalized label. -/
def TableDetectionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G), B.Presents x → x.G.Tempered x.ψ → D.ECR1 x →
    TableDetection.{u,v,w,i,g,r,o,j,b,h,z,e,a,p,k,q} B D x X w' →
    (∃ i, Nontrivial (functionals w'.U w'.χ (X.Q.π i))) ∧
    (Fintype.card X.Q.I = 1 → UnitMultiplicity w'.U w'.χ X.Q.π ∧ X.GenericAt w')

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TableDetectionStatement
