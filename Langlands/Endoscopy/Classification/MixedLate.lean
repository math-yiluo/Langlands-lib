import Langlands.Endoscopy.Classification.PadicLate
import Langlands.Endoscopy.Classification.GeneralStep

/-! # Reusing the mixed rows for the two late steps -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index
universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F))

/-- Either construction of a proper row may be used. -/
def ProperRow (G : Index (Quadratic (localWeilGroup F))) (ψ : G.Param) : Prop :=
  L.MixedRow G ψ ∨ (L.ops G.extension).ResidualInput.{u,v,w,i,u,max u h,o,a,l} (G.key ψ)

/-- The separate residual input is required at most on the co-tempered range. -/
structure MixedLateSources (N : ℕ) : Prop where
  restricted : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → C.restricted G
  mixed : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N → L.MixedInput C G
  earlier : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    L.EarlierInput.{u,v,w,i,u,max u h,o,a,e,j,z,b} G
  tempered : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → ∀ ψ, G.Tempered ψ → L.PadicTests F G ψ
  strings : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      L.TowerStrings F G.extension
  coProper : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → G.CoTempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      L.ProperRow.{u,v,w,i,h,o,a,l} F G ψ

end LocalSystem

/-- Positivity from either proper row, the steps at fixed degree and
an application starting with only tempered and co-tempered relations there. -/
def MixedLateStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W),
      let D := L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C
      let A := L.componentClaims D
      let S := L.MixedLateSources.{u,v,w,i,h,o,a,e,j,z,b,l} F D
      (∀ G, A.Below G → A.AllParameters G → ∀ ψ, ¬ G.Tempered ψ →
        ¬ (L.table G.extension).DistinctGood (G.key ψ) → L.TowerStrings F G.extension →
        L.ProperRow.{u,v,w,i,h,o,a,l} F G ψ →
          (L.table G.extension).PositiveInduction (L.ops G.extension).linear (G.key ψ) ∧
            (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
      (∀ N, S N → ∀ G : Index (Quadratic W), G.degree = N → L.ComponentLateSteps D G) ∧
      ((∀ N, S N) → ∀ G, A.Below G → (∀ ψ, G.Tempered ψ → L.Relations G ψ) → A.CoRelations G →
        A.AllParameters G ∧ A.unitarityInput G ∧ A.UnitaryStage G) ∧
      (S 4 → A.Below (oddSO 2) → (∀ ψ, (oddSO 2).Tempered ψ → L.Relations (oddSO 2) ψ) →
        A.CoRelations (oddSO 2) → L.Relations (oddSO 2) (mixedPlane W) ∧
          (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W)))

end Langlands.Endoscopy.Classification
