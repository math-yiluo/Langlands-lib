import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # Support and independence of the neighborhood in a central covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

/-- Include geometric distributions by enlarging the allowed carrying set. -/
def enlarge {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F) {A B : Set (rationalPoints X.G)}
    (h : A ⊆ B) : geomIn X A →ₗ[ℂ] geomIn X B :=
  Submodule.inclusion (by rintro a ⟨O,ho,hO,hd⟩; exact ⟨O,ho.trans h,hO,hd⟩)

end CentralCoverChart
open CentralCoverChart

/-- The two transposes preserve the indicated support bounds and agree on the
common chart, including restriction to any smaller invariant chart. -/
def CoverAgreementLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    HasCuts G C.downstairs → HasCuts S C.upstairs → ∀ T : C.Passage,
    (∀ A (ha : A ⊆ C.upstairs) (a : geomIn S A),
      (T.forward (enlarge S ha a)).val ∈ geomIn G (C.projected A)) ∧
    (∀ O (ho : O ⊆ C.downstairs) (b : geomIn G O),
      (T.reverse (enlarge G ho b)).val ∈ geomIn S (C.starPart O)) ∧
    ∀ (D : CentralCoverChart G S), D.q = C.q → D.Z = C.Z →
      HasCuts G D.downstairs → HasCuts S D.upstairs → ∀ R : D.Passage,
      (∀ A (ha : A ⊆ C.upstairs) (hb : A ⊆ D.upstairs) (a : geomIn S A),
        (T.forward (enlarge S ha a)).val = (R.forward (enlarge S hb a)).val) ∧
      (∀ O (ho : O ⊆ C.downstairs) (hp : O ⊆ D.downstairs),
        (∀ y ∈ O, ∃ z : C.Z, ∃ x ∈ C.upstairs ∩ D.upstairs, y = z.val * C.proj x) →
        ∀ b : geomIn G O, (T.reverse (enlarge G ho b)).val = (R.reverse (enlarge G hp b)).val)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.enlarge
#check Langlands.Stabilization.Local.Weighted.CoverAgreementLaws

end Langlands.Stabilization.Local.Weighted
