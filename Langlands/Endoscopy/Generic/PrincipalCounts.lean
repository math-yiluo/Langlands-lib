import Langlands.Endoscopy.Generic.TableDetection

/-! # Common generic counts from bounded principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical
universe u v w i g r o j b h z e a p k q d

/-- A common ordinary chart for a family of Whittaker data, with adjoint
and detection tests at the base normalization of the table. -/
inductive CountTests {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    {R : Type d} (w' : R → WhittakerDatum F X.G) : Prop where
  | mk (H : TableChart B X X.w₀)
      {G : Type g} [Group G] [TopologicalSpace G] (α : G ≃ₜ* (D.gl x).glGroup.X)
      (ψ : UnitaryAdditiveCharacter F) {J : Type p} [Fintype J]
      (M : GermModel.{h,j,z,p,k} ψ X.μ X.Q.characters J) [ContinuousSMul X.G M.Y]
      (s : ℕ → Fˣ) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G)
      (limit : Tendsto (fun n => (s n : F)) atTop (𝓝 0))
      (orbital : M.Orbital) (scaled : M.Scaled s U)
      (outer : B.C.kind (B.P x).group = .evenO → ∃ τ : Module.End ℂ (SchwartzBruhat M.Y),
        OuterCompatible (M.expansion s U) H.c τ)
      (orbit : ∀ r, ∃ j₀, GermModel.AtOrbit.{h,j,z,p,k,q} M j₀ (w' r).U (w' r).χ)
      (transfer :
        let R := (tablePrincipalTests B D x α H.β).projected H.projection
        let M₀ : RegularChart X.G M.Y J :=
          ⟨U, fun j => (M.D.regular j).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
        let L := D.gl x
        let T := (BaseChange.twistedDistribution L.glGroup.haar (L.glGroup.model L.rep).representation
          L.rep.property L.extension.toLinearMap).comp (TestFunction.pullback α.symm.toHomeomorph).toLinearMap
        (M₀.projected H.projection).AdjointTests R.Matches ∧
        (M₀.projected H.projection).Detects R.Matches T)

/-- The positive integer is common to the specified family of data. -/
def PrincipalCountsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    {R : Type d} (w' : R → WhittakerDatum F X.G),
    B.Presents x → x.G.Tempered x.ψ → X.full X.w₀ = B.packet x → D.ECR1 x →
    CountTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,p,k,q,d} B D x X w' →
    ∃ n : ℕ, 0 < n ∧ ∀ r, ∑ i, indicator (Nontrivial
      (functionals (w' r).U (w' r).χ (X.Q.π i))) = n

end Langlands.Endoscopy.Generic
