import Langlands.Endoscopy.Classification.ExtendedParameters
import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicModels

/-! # The local unitarity stage at a finite place -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter.GlobalGL GlobalPacket.Exhaustion
set_option autoImplicit false
universe u v w i g r o a z

/-- At a fixed finite index, the range of the local unitarity stage in enlarged
parameter coordinates. A place group and occurrence set can be identified
with this packet by arbitrary specified isomorphisms. The equivalence test
recovers the actual label, even in the presence of repeated occurrences. -/
def LocalizedUnitarityStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (C : Comparisons W) (G : Index (Quadratic W)), (L.claims C).UnitaryStage G →
    ∀ x : G.PlusParam, WeilBounded x.val ↔
    ∃ ψ : G.Param, G.boundedInclusion ψ = x ∧
      let B := L.table G.extension
      let D := B.group (G.key ψ)
      let P := B.packet (G.key ψ)
      ∀ (H : Type) [Group H] [TopologicalSpace H] (e : H ≃ₜ* D.X)
        (J : Type z) (j : J ≃ P.Occ),
        ∃ M : J → SmoothModel.{r} H, ∀ b : J, (M b).ρ.IsIrreducible ∧
          ∀ σ : LocalGroup.Irr.{g,r} D,
            Nonempty (Representation.Equiv ((M b).ρ.comp e.symm.toMulEquiv.toMonoidHom)
              (D.model σ).representation) ↔ σ = P.label (j b)

end Langlands.Endoscopy.Classification
