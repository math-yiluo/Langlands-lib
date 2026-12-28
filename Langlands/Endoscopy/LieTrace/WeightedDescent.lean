import Langlands.Endoscopy.LieTrace.OrbitalEscape
import Langlands.Endoscopy.LieTrace.SliceDescent

/-! # Howe finiteness with errors under conjugation -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v

section
variable (H : Type*) {V : Type u} [TopologicalSpace V] [SMul H V]
  {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V))

/-- All distributions vanish on tests vanishing on the translates of a single
compact set. -/
def CompactModuloAction : Prop :=
  ∃ K : Set V, IsCompact K ∧ ∀ i f, (∀ y ∈ K, ∀ g : H, f (g • y) = 0) → D i f = 0

/-- For each source period, one finite-dimensional subspace bounds the defects of
invariance simultaneously for all group elements and all tests with that period. -/
def FiniteActionErrors [AddCommGroup V] : Prop :=
  ∀ L : CosetLevel V, ∃ W : Submodule ℂ (I → ℂ), W.FG ∧
    ∀ (g : H) (f f' : SchwartzBruhat V), f ∈ latticeInvariantTests L.group →
      (∀ x, f' (g • x) = f x) → (fun i => D i f - D i f') ∈ W
end

/-- Descent for distribution families on a reductive Lie algebra, allowing the
finite-dimensional defects that occur for proper Levi subgroups. -/
def WeightedDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat (Space G))),
      CompactModuloAction (rationalPoints G) D → FiniteActionErrors (rationalPoints G) D →
        HoweFinite D

end Langlands.Endoscopy.LieTrace
