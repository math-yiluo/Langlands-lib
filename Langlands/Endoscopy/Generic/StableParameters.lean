import Langlands.Endoscopy.LieKernel.Analysis

/-! # Stable conjugacy as the topology of regular parameters -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u o

/-- Stable conjugacy on the rational Lie algebra, including singular points. -/
def stableSetoid {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] : Setoid (Space H) where
  r x y := y ∈ LieKernel.stable H K x
  iseqv := by
    refine ⟨fun _ => ⟨1, by rw [map_one, Module.End.one_apply]⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg⟩
      exact ⟨g⁻¹, by rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply]⟩
    · rintro x y z ⟨g, hg⟩ ⟨h, hh⟩
      exact ⟨h * g, by rw [map_mul, Module.End.mul_apply, hg, hh]⟩

/-- Projection to the space of stable classes with its quotient topology. -/
def stableProjection {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] :
    Space H → Quotient (stableSetoid K H) := Quotient.mk _

/-- A continuous family of pairwise distinct regular stable classes is an open
parameter space if its parameters can be recovered locally on every rational Cartan. -/
def StableParametersStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (E : Cartans H) {Ω : Type o} [TopologicalSpace Ω] (p : Ω → Space H),
    IsConnectedReductive H → Continuous p →
    (∀ w v, p v ∈ LieKernel.stable H K (p w) → v = w) →
    (∀ w v, v ∈ LieKernel.stable H K (p w) → Regular H v) →
    (∀ i (z : Cartan H (E.point i)) w, z.val ∈ LieKernel.stable H K (p w) →
      ∃ r : Cartan H (E.point i) → Ω, ContinuousAt r z ∧ r z = w ∧
        ∀ᶠ v in 𝓝 z, v.val ∈ LieKernel.stable H K (p (r v))) →
    IsOpenEmbedding (fun w => stableProjection K H (p w))

end Langlands.Endoscopy.Generic
