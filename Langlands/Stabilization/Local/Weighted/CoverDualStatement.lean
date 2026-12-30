import Langlands.Stabilization.Local.Weighted.CoverClassesStatement
import Langlands.Stabilization.Local.Weighted.CoverSupportStatement

/-! # Passage through a covering on geometric distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F) (V : Set (rationalPoints X.G))

/-- Ambient distributions carried by a finite collection of orbits in `V`. -/
def geomIn : Submodule ℂ (Dist X.tests) where
  carrier := {δ | ∃ O ⊆ V, FiniteOrbits (rationalTwist X.α) O ∧
    δ ∈ onSet (A := X.tests) (schwartzBruhatSubmodule (rationalPoints X.G)).subtype id O}
  zero_mem' := ⟨∅, Set.empty_subset _, ⟨∅, Set.finite_empty, fun _ hy => False.elim hy⟩,
    Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨O,ho,hO,ha⟩ ⟨N,hn,hN,hb⟩
    exact ⟨O ∪ N, Set.union_subset ho hn, hO.union hN, Submodule.add_mem _
      (onSet_mono _ _ Set.subset_union_left ha) (onSet_mono _ _ Set.subset_union_right hb)⟩
  smul_mem' := by
    rintro c a ⟨O,ho,hO,ha⟩
    exact ⟨O,ho,hO,Submodule.smul_mem _ c ha⟩

def ambient : geomIn X V →ₗ[ℂ] sourceGeom X :=
  Submodule.inclusion (by rintro a ⟨O,-,hO,ha⟩; exact ⟨O,hO,ha⟩)

/-- Local separation on finite orbit supports by invariant clopen sets. -/
def HasCuts : Prop :=
  ∀ O ⊆ V, FiniteOrbits (rationalTwist X.α) O →
    ∃ W : OrbitCut (rationalTwist X.α), O ⊆ W.carrier ∧ W.carrier ⊆ V

end CentralCoverChart

open CentralCoverChart

/-- The two transpose maps, with the support of the first one narrowed to
the image of the star neighborhood and the second evaluated by extension. -/
def CoverDualLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    HasCuts G C.downstairs → HasCuts S C.upstairs →
    (∃! P : geomIn S C.upstairs →ₗ[ℂ] geomIn G (C.proj '' C.upstairs),
      ∀ δ U, C.Representatives U → ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
        (∀ x, φ.val x = C.average U f.val x) →
        (P δ).val (G.tests.classOf f.val) = δ.val (S.tests.classOf φ.val)) ∧
    (∃! R : geomIn G C.downstairs →ₗ[ℂ] geomIn S C.upstairs,
      ∀ δ (d : almostGeom G), restrictGeom G d = ambient G C.downstairs δ →
        ∀ (φ : coverTests C.upstairs) (f : acTests G C.downstairs),
          (∀ z : C.Z, ∀ x ∈ C.upstairs, f.val.val (z.val * C.proj x) = φ.val x) →
          (R δ).val (S.tests.classOf φ.val) = d.val ((sourceChart G).almost.classOf f.val))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.ambient
#check Langlands.Stabilization.Local.Weighted.CoverDualLaws

end Langlands.Stabilization.Local.Weighted
