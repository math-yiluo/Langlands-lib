import Langlands.Endoscopy.Classification.InducedUnitarity
import Langlands.Endoscopy.Classification.LateComparison
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.Classification.MixedPlane

/-! # The two stages following the local packet relations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Weil.Local

universe u v w i g r o a e j z b
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- No paired remainder and no repeated good block. -/
def DistinctGood (x : Key K) : Prop :=
  (B.P x).bad = 0 ∧ Function.Injective (B.P x).block

/-- Proper induction data including the correspondence with the marked
packet, for the given assignment of general linear representations. -/
def PositiveInduction (T : B.GeneralLinear) (x : Key K) : Prop :=
  ∃ (p : B.ProperInduction x) (P : ParabolicModel (B.group x).X (p.Levi T)),
    P.Normalized (B.group x) ∧
    (∀ l, (T.group (B.C.dim (p.gl l))).Unitary (T.rep (p.gl l))) ∧
    ∃ d : p.Decomposition T P, d.Assigned

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- Range for which the late global calculation is required. -/
def GlobalCase (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  0 < G.degree ∧ ¬ G.Tempered ψ ∧ (L.table G.extension).DistinctGood (G.key ψ)

/-- Earlier global comparison and discrete realization on the same fibre. -/
def EarlierInput (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ F : (L.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,e,j,z} (G.key ψ),
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b} ∧ F.Earlier

/-- The predicate used for `Comparisons.late`. -/
def LateInput (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ F : (L.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,e,j,z} (G.key ψ),
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b} ∧ F.Extracted

/-- The earlier restricted comparison and the final conclusion are unchanged. -/
def lateComparisons : Comparisons W where
  restricted := C.restricted
  late := L.LateInput.{u,v,w,i,g,r,o,a,e,j,z,b}
  spectral := C.spectral

/-- Inputs to the unitarity stage on the two local ranges. -/
structure LocalForms (G : Index (Quadratic W)) : Prop where
  early : L.Early C G
  tempered : ∀ ψ : G.Param, ∀ π : ((L.table G.extension).group (G.key ψ)).Irr.{g,r},
    ((L.table G.extension).group (G.key ψ)).Tempered π →
    ((L.table G.extension).group (G.key ψ)).Unitary π
  induced : (L.claims C).Below G → (L.claims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (L.table G.extension).PositiveInduction (L.ops G.extension).linear (G.key ψ)

/-- Exactly the hypotheses available at the late and unitarity steps of
`Claims.Steps`, specialized to one index. -/
def LateSteps (G : Index (Quadratic W)) : Prop :=
  let A := L.claims C
  (A.Below G → A.AllParameters G → A.unitarityInput G) ∧
  (A.Below G → A.AllParameters G → A.unitarityInput G → A.UnitaryStage G)

/-- Independent obligations at one standard degree. -/
structure LateSources (N : ℕ) : Prop where
  earlier : ∀ G : Index (Quadratic W), G.degree = N →
    (L.claims C).Below G → (L.claims C).AllParameters G →
    L.EarlierInput.{u,v,w,i,g,r,o,a,e,j,z,b} G
  forms : ∀ G : Index (Quadratic W), G.degree = N → L.LocalForms C G

end LocalSystem

/-- Fixed degree, all indices, and the mixed degree-four parameter over a
nonarchimedean local field. -/
def LateStagesStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (N : ℕ),
    let D := L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C
    L.LateSources.{u,v,w,i,g,r,o,a,e,j,z,b} D N →
      ∀ G : Index (Quadratic W), G.degree = N → L.LateSteps D G) ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W),
      let D := L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C
      let A := L.claims D
      (∀ N, L.LateSources.{u,v,w,i,g,r,o,a,e,j,z,b} D N) →
        (∀ G, L.LateSteps D G) ∧
        (¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
          (A.Below (oddSO 2) → A.AllParameters (oddSO 2) →
            (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W))))

end Langlands.Endoscopy.Classification
