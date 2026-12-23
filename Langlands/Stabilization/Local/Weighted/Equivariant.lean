import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # The recursion defining the equivariant weighted orbital integral -/

noncomputable section
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w a b c d

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [AddCommGroup A]
  {D : HeightChart G A} {ι : Type w} (O : OrbitalChart D ι)
  {V : Type a} [AddCommGroup V] [Module ℂ V] {Λ : Type b} [Fintype Λ]
  {L : Λ → Tests.{c,d}}

/-- MW II.1.6 with Haar measures fixed. `V` is the source distribution
space. The proper Levi tests `L l` are almost compact. -/
def weightedDifference (J : V →ₗ[ℂ] Distribution G)
    (φ : ∀ l, SchwartzBruhat G →ₗ[ℂ] (L l).Q) (I : ∀ l, V →ₗ[ℂ] Dist (L l)) :
    V →ₗ[ℂ] Distribution G :=
  J - ∑ l, (φ l).dualMap.comp (I l)

/-- The compact quotient step. The kernel condition is the descent of the
weighted difference to the invariant test quotient. -/
def equivariantWeighted (J : V →ₗ[ℂ] Distribution G)
    (φ : ∀ l, SchwartzBruhat G →ₗ[ℂ] (L l).Q) (I : ∀ l, V →ₗ[ℂ] Dist (L l))
    (h : ∀ γ, O.compact.kernel ≤ LinearMap.ker (weightedDifference J φ I γ)) :
    V →ₗ[ℂ] Dist O.compact where
  toFun γ := O.compact.kernel.liftQ (weightedDifference J φ I γ) (h γ)
  map_add' x y := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := O.compact.kernel.mkQ_surjective f
    exact LinearMap.congr_fun (map_add (weightedDifference J φ I) x y) g
  map_smul' r x := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := O.compact.kernel.mkQ_surjective f
    exact LinearMap.congr_fun (map_smul (weightedDifference J φ I) r x) g

/-- Dependence of a compact-test distribution on finitely many height slices. -/
def FiniteHeights (C : HeightChart G A) (T : Distribution G) : Prop :=
  ∃ S : Finset A, ∀ f : SchwartzBruhat G, (∀ y ∈ S, C.compactCut (HeightChart.point y) f = 0) →
    T f = 0

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The same finiteness on the almost compact orbital quotient. -/
def FiniteComponents (T : Dist O.almost) : Prop :=
  ∃ S : Finset A, ∀ x : O.almost.Q, (∀ y ∈ S, O.component y x = 0) → T x = 0

/-- Extension to almost compact orbital classes with finite height dependence. -/
def ExtendsWeighted (T : V →ₗ[ℂ] Dist O.compact) (U : V →ₗ[ℂ] Dist O.almost) : Prop :=
  ∀ γ, FiniteComponents O (U γ) ∧ (U γ).comp O.ofCompact = T γ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.equivariantWeighted
#check Langlands.Stabilization.Local.Weighted.ExtendsWeighted
