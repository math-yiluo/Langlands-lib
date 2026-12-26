import Langlands.Endoscopy.Archimedean.LeviTraceSupport

/-! # Twisted trace distributions for induced elliptic sections -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer

universe u v w d k y

/-- Induce an elliptic lift inside the full Levi, then induce to the ambient group. -/
abbrev LeviSection.induced {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {ω : G →* ℂ} {J : Type k}
    (S : LeviSection.{u,w,d,k,y} R ω J) (j : J) (Q : ParabolicPair S.P.leviGroup)
    (h : Q.leviSubgroup = (S.sectionData.rep j).val.levi) (ν : Q.ComplexDual) (η : S.P.ComplexDual) :=
  let π := (S.sectionData.rep j).val.inducedRep Q h ν
  S.P.normalizedInduction (π.restrictToZeroLevi S.P) η

/-- Uniform multiplicity in both exponents and distribution characters for
every twisted intertwiner and height twist, with uniform support on left types. -/
def LeviSectionTraceStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J),
    let A := Tests.smooth R B hB δ
    ∀ Ω : Finset A.Types, ∃ F : Finset J, ∀ (j : J) (Q : ParabolicPair S.P.leviGroup)
      (h : Q.leviSubgroup = (S.sectionData.rep j).val.levi), ∃ C : ℝ,
      ∀ (ν : Q.ComplexDual) (η : S.P.ComplexDual),
      HasKTypeMultiplicityBound R (S.induced j Q h ν η) C ∧
      ∀ [m : MeasurableSpace G] [b : BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        (T : TwistedIntertwiner B ω (S.induced j Q h ν η) δ) {n : ℕ} (H : Height B n)
        (z : PW.Parameter n),
        HasKTypeMultiplicityBound R (T.extend.modify (H.twist ω z)).ordinary C ∧
        ∃ D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ,
          OmegaRepresentation.IsTestDistribution R B D ∧
          (∀ γ, ∀ f : OmegaRepresentation.tests R B,
            (T.extend.modify (H.twist ω z)).HasTrace γ μ f.val (D f)) ∧
          (∃ M ∈ S.models hB δ j, @IsTraceOf.{u,v,max u w,max u w} A m b δ μ ω M D) ∧
          ∀ f : OmegaRepresentation.tests R B, f.val ∈ typeSum A.left ↑Ω → j ∉ F → D f = 0

end Langlands.Endoscopy.Archimedean
