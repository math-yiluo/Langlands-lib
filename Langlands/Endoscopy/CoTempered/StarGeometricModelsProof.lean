import Langlands.Endoscopy.CoTempered.StarGeometricModels

/-! # Deriving lower targets, support and recursive comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne PacketCoordinates
open JacquetBlocks JacquetOccurrence JacquetGamma
open scoped Classical
open NonabelianSystem.DeligneHenniart StarPowerRow
universe u g r i o w t v k a l s f q j z s₁ s₂ h₀ j₀ p₀ z₀ z₄ b₀
set_option maxHeartbeats 6000000

/-- Transport of boundedness of Weil models along an equality of places: if the
two families of Weil models agree up to `HEq` over equal places, boundedness of
the second family gives boundedness of the first. -/
private theorem moveBound {V : Type t} [Group V] [TopologicalSpace V]
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ) {P Q : StarPlace.{u,t} V} (e : P = Q)
    (b : ∀ x : Λ, weilSubgroup P.F P.E →* ComplexGL (S.deg x))
    (c : ∀ x : Λ, weilSubgroup Q.F Q.E →* ComplexGL (S.deg x)) (h : HEq b c)
    (hc : ∀ x, BoundedOnWeil (c x)) : ∀ x, BoundedOnWeil (b x) := by
  subst Q
  exact (eq_of_heq h).symm ▸ hc

/-- `StarGeometricModelsStatement`: the shortened keys and the recursive
comparisons, built on the actual Jacquet table supplied by `StarGeometricData`. -/
theorem starGeometricModels :
    StarGeometricModelsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂,h₀,j₀,p₀,z₀,z₄,b₀} := by
  intro lem V _ _ L G Λ S A U W _ B assigned range cat coords det closed trace bound reg act data c onto Z
  let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  obtain ⟨J,⟨geometry⟩,branch⟩ := data c onto Z
  have lower := lem.lower lem.change lem.key lem.assembly lem.direct lem.matrix lem.index
    cat coords det (L.presents _) (F := c.X.D.factors) (base := c.T.base)
    c.blocks.basis Z.M Z.coordinates Z.tempered
  refine ⟨J,⟨⟨geometry.tower,geometry.finite,geometry.nonzero,geometry.rank,geometry.signs,
    reg,act,lower,geometry.diagrams,geometry.pairs⟩⟩,?_⟩
  intro M actual
  obtain ⟨P,init,first,words,mixed⟩ := branch M actual
  refine ⟨P,init,first,?_,mixed⟩
  have absent (σ : TableOcc B) : TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,b₀}
      M.T.L σ M.T.jac := by
    rw [M.labels]
    exact geometry.absent _ actual σ
  have outside (ρ : W) (σ : TableOcc B) := JacquetOccurrence.outsideOfTransfer M.T σ (absent σ) ρ
  have inf : Infinitesimal c.X.D.factors := by
    apply lem.inf lem.complete c.mark M.D.row M.D.dual M.D.assigned A c.inRange.2
    rw [M.dual]
    exact trace
  have good := (lem.good lem.support lem.parity M cat coords closed trace).1
  have bounds := moveBound S c.inRange.2.1.1 c.mark.ordinary.weil A.E.weil c.inRange.2.2.1 bound
  obtain ⟨supp,lines⟩ := lem.lines lem.weights lem.rigid c Z.M Z.Z (L.presents _ _) (L.presents _ _)
    good (Z.tempered _ c.mark.ordinary.temp c.mark.ordinary.coord).some (fun h _ => bounds h.ρ) inf
  let R : M.T.Realization c.X.D.factors.E.field := ⟨J,geometry.tower,actual⟩
  have family : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀) τ,
      (C.CaseA ∧ M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ ∨
        C.CaseB ∧ M.T.spectrum.prev C.ρ C.d M.D.occ = some τ) →
      c.pres.residual.G.SameFamily τ.key.G ∧ (G.extension = none →
        (B).C.det ((B).P τ.transpose).blocks = (B).C.det ((B).P c.pres.residual).blocks) := by
    intro _ C τ hit
    have same : c.pres.residual.G.SameFamily τ.key.G := by
      rcases hit with ⟨_,h⟩ | ⟨_,h⟩
      · exact (R.ascend h).same
      · exact (R.prev h).same
    exact ⟨same,det.sameFamily (L.presents _ c.pres.residual) (L.presents _ τ.transpose) same⟩
  exact StarPowerRow.recursion M P lem.rules range good inf supp lines outside family words.even words.odd
    (fun h C ha τ hit param one empty small =>
      StarPowerRow.boundary M C ha hit param one empty assigned lem.rules inf (outside C.ρ)
        (words.boundary h C ha τ hit param one empty small))

end Langlands.Endoscopy.CoTempered
