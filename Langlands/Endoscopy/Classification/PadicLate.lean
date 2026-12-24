import Langlands.Endoscopy.Classification.BinaryTransfer
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # The two late steps on a local Weil group -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind

universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F))

/-- Tests before using the principal character relation. -/
def PadicTests (G : Index (Quadratic (localWeilGroup F))) (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  (¬ H.AbelianIndexTwo → B.TemperedMembers x) ∧
    (H.AbelianIndexTwo → IsCompact (H.identity : Set H.X) ∨
      ∃ (q : G = binaryIndex F) (e : ReciprocityCandidate F), L.BinaryTransfer F e (q ▸ ψ))

/-- Use the general linear assignment already in the operators of this tower. -/
def TowerStrings (K : Option (Quadratic (localWeilGroup F))) : Prop :=
  let B := L.table K
  ∃ (E : PadicField.{u} p) (ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b))
    (M : B.TensorCatalog ρ) (e : ReciprocityCandidate E) (c : SupercuspidalMap.{u,0,max u h} E),
    SupercuspidalDeterminantCompatibility E e c ∧ (L.ops K).linear.FromRows E c M.weilRow

/-- Inputs at degree `N`, with the global comparison only on distinct good rows. -/
structure PadicLateSources (N : ℕ) : Prop where
  earlier : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    L.EarlierInput.{u,v,w,i,u,max u h,o,a,e,j,z,b} G
  tempered : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → ∀ ψ, G.Tempered ψ → L.PadicTests F G ψ
  proper : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (L.ops G.extension).ResidualInput.{u,v,w,i,u,max u h,o,a,l} (G.key ψ) ∧
        L.TowerStrings F G.extension

end LocalSystem

/-- Tempered members from early relations, both ordered steps at fixed
standard degree, and unitarity at every index including the mixed plane. -/
def PadicLateStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W),
      let D := L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C
      let A := L.componentClaims D
      let S := L.PadicLateSources.{u,v,w,i,h,o,a,e,j,z,b,l} F D
      (∀ G : Index (Quadratic W), ∀ ψ, G.Tempered ψ → A.ecr1 G ψ → L.PadicTests F G ψ →
        (L.table G.extension).ComponentTemperedMembers (G.key ψ) ∧
          (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
      (∀ N, S N → ∀ G : Index (Quadratic W), G.degree = N →
        (A.Below G → (∀ ψ, G.Tempered ψ → A.Relations G ψ ∧ A.multiplicityFree G ψ) →
          A.TemperedStage G) ∧ L.ComponentLateSteps D G) ∧
      ((∀ N, S N) → (∀ G, A.Below G → A.AllParameters G → A.unitarityInput G ∧ A.UnitaryStage G) ∧
        ¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
        (A.Below (oddSO 2) → A.AllParameters (oddSO 2) →
          (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W))))

end Langlands.Endoscopy.Classification
