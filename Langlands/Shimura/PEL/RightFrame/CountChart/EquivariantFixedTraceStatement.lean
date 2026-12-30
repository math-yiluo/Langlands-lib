import Langlands.Shimura.LevelHecke
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Simultaneous fixed-vector trace relations with equivariant endomorphisms -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

universe w

/-- Finitely many irreducible tests suffice to transfer a trace relation from
ordinary invariants to a finite family with equivariant endomorphisms. -/
def EquivariantFixedTraceStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (I K : CompactOpenLevel G), I.subgroup ≤ K.subgroup →
  ∀ {J : Type w} (s : Finset J) (V : J → SmoothRep.{0,0,0} ℂ G),
    (∀ j, (V j).IsAdmissible) →
  ∀ (u : ∀ j, (V j).representation.IntertwiningMap (V j).representation),
  ∃ S : Set (IrreducibleAdmissibleRep.{0,0,0} (k := ℂ) (G := G)), S.Finite ∧
  ∀ {ι : Type} (t : ι → G) (a : ι →₀ ℂ),
    (∀ π ∈ S, (Module.finrank ℂ (fixedVectors π.obj.representation K.subgroup) : ℂ) =
      ∑ d ∈ a.support, a d * LinearMap.trace ℂ _
        (LevelHecke.heckeOperator π.obj.representation I I (t d))) →
    ∀ j ∈ s, LinearMap.trace ℂ _ (fixedVectorsMap (u j) K.subgroup) =
      ∑ d ∈ a.support, a d * LinearMap.trace ℂ _
        ((LevelHecke.heckeOperator (V j).representation I I (t d)).comp
          (fixedVectorsMap (u j) I.subgroup))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
