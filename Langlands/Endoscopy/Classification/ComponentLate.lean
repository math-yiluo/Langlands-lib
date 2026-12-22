import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.LateSpeh
import Langlands.Endoscopy.Classification.ResidualInduction
import Langlands.Endoscopy.Classification.TemperedForms

/-! # The late steps with component temperedness -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Weil.Local

universe u v w i g r o a e j z b l h

/-- A nonzero functional on which the subgroup acts through a character
of modulus one. Only its transformation law on this subgroup is required. -/
def CharacterQuotient {G : Type g} [Group G] (U : Subgroup G)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ (χ : U →* ℂˣ) (f : Module.Dual ℂ V), (∀ t, ‖(χ t : ℂ)‖ = 1) ∧ f ≠ 0 ∧
    ∀ t : U, ∀ v, f (ρ t.val v) = (χ t : ℂ) * f v

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- Only use the full-center test away from the abelian index-two case. -/
def TemperedTests (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  (H.AbelianIndexTwo → ∀ k : (B.packet x).Occ,
      CharacterQuotient H.identity.toSubgroup (H.model ((B.packet x).label k)).representation) ∧
    (¬ H.AbelianIndexTwo → B.TemperedMembers x)

/-- Independent inputs to the local steps at one standard degree. -/
structure ComponentLateSources (p : ℕ) [Fact p.Prime] (N : ℕ) : Prop where
  earlier : ∀ G : Index (Quadratic W), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    L.EarlierInput.{u,v,w,i,g,r,o,a,e,j,z,b} G
  tempered : ∀ G : Index (Quadratic W), G.degree = N → (L.componentClaims C).Below G →
    ∀ ψ, G.Tempered ψ → L.TemperedTests G ψ
  proper : ∀ G : Index (Quadratic W), G.degree = N → (L.componentClaims C).Below G →
    (L.componentClaims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      let R := L.ops G.extension
      R.ResidualInput.{u,v,w,i,g,r,o,a,l} (G.key ψ) ∧
        ∃ F : PadicField.{l} p, R.linear.ProperSpeh.{u,v,w,i,g,r,o,l,h} F (G.key ψ)

/-- The two ordered implications on the same occurrence table. -/
def ComponentLateSteps (G : Index (Quadratic W)) : Prop :=
  let A := L.componentClaims C
  (A.Below G → A.AllParameters G → A.unitarityInput G) ∧
  (A.Below G → A.AllParameters G → A.unitarityInput G → A.UnitaryStage G)

end LocalSystem

/-- Unitarity from a character on a finite-index subgroup, the two late
steps at fixed degree, and the simultaneous local application. -/
def ComponentLateStatement : Prop :=
  (∀ {G : Type g} [Group G] (U : Subgroup G) [U.FiniteIndex]
      {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → CharacterQuotient U ρ → IsUnitarizable ρ) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W]
      (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param),
      L.TemperedTests G ψ →
        (L.table G.extension).ComponentTemperedMembers (G.key ψ) ∧
          (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
  (∀ {p : ℕ} [Fact p.Prime] {W : Type u} [Group W] [TopologicalSpace W]
      (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (N : ℕ),
      let D := L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C
      L.ComponentLateSources.{u,v,w,i,g,r,o,a,e,j,z,b,l,h} D p N →
        ∀ G : Index (Quadratic W), G.degree = N → L.ComponentLateSteps D G) ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W),
      let D := L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C
      let A := L.componentClaims D
      (∀ N, L.ComponentLateSources.{u,v,w,i,g,r,o,a,e,j,z,b,l,h} D p N) →
        (∀ G, L.ComponentLateSteps D G) ∧
        (¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
          (A.Below (oddSO 2) → A.AllParameters (oddSO 2) →
            (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W))))

end Langlands.Endoscopy.Classification
