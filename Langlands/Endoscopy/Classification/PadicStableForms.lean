import Langlands.Endoscopy.Classification.StablePacketComparison
import Langlands.Endoscopy.Classification.PadicAssembly
import Langlands.Endoscopy.Classification.MixedIsolation

/-! # Invariant forms for packet occurrences from stable values -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a l d b m n e₀ j₀ z₀ b₀

/-- Each occurrence gives an irreducible admissible model with an invariant
positive form. Every irreducible representative of its label admits an
intertwining equivalence to the model and the form pulls back along each one. -/
def PacketTable.OccurrenceForms {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  ∀ j : (B.packet x).Occ,
    let c := (B.packet x).label j
    let V := (B.group x).model c
    V.IsIrreducible ∧ IsAdmissible V.representation ∧
      ∃ h : InvariantPositiveForm V.representation,
        ∀ (U : SmoothRep.{0,g,r} ℂ (B.group x).X) (hu : U.IsIrreducible),
          SmoothRep.irreducibleIsoClass U hu = c.val →
            Nonempty (U.representation.Equiv V.representation) ∧
              ∀ e : U.representation.Equiv V.representation,
                ∃ h' : InvariantPositiveForm U.representation,
                  ∀ v w, h'.inner v w = h.inner (e v) (e w)

/-- The p-adic stage on the original table, with a separate one-row
application outside both the tempered and co-tempered ranges. -/
def PadicStableFormsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K), B.OccurrenceForms x ↔ B.UnitaryMembers x) ∧
  (LateStableEvaluationStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n} →
    ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
      let W := localWeilGroup F
      ∀ (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W),
        (∀ (C : Comparisons W) (G : Index (Quadratic W)),
          let A := L.row.componentClaims
            (L.row.squareComparisons.{u,v,w,i,u,max (u+1) r,o,a,o,u} C)
          L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G →
          L.StablePrior.{u,v,w,i,u,max (u+1) r,o,a,l,d,b,m,n} G →
            A.unitarityInput G ∧ A.UnitaryStage G ∧
              ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ)) ∧
        (¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
          let x := (oddSO 2).key (mixedPlane W)
          (L.transfer none).PointECR2 x →
          ∀ Γ : (L.table none).Globalization.{u,v,w,i,u,max (u+1) r,o,0} x,
            Γ.StableStage.{u,v,w,i,u,max (u+1) r,o,a,l,d,b,m,n} (L.transfer none) →
              (L.table none).OccurrenceForms x))

end Langlands.Endoscopy.Classification
