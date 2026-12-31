import Langlands.Endoscopy.LieTrace.LeviHowe

/-! # Pointwise limits of finite sums of orbital distributions -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Filter _root_.Topology
universe u v w t

/-- The space of restrictions to tests with a given group of periods. -/
def periodSpan {V : Type u} [AddCommGroup V] [TopologicalSpace V] {K : Type w}
    (D : K → Module.Dual ℂ (SchwartzBruhat V)) (L : AddSubgroup V) :
    Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)) :=
  Submodule.span ℂ (Set.range fun k => (D k).comp (latticeInvariantTests L).subtype)

/-- Pointwise limits along varying generic shifts inherit neighborhood
support. At any period with finite-dimensional span, the limiting rows
belong to the same span. -/
def LimitHoweStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [TopologicalSpace V]
    {H : Type u} [SMul H V] {K : Type w} (Z : K → V)
    (D : K → Module.Dual ℂ (SchwartzBruhat V)),
    (∀ k (f : SchwartzBruhat V), (∀ g : H, f (g • Z k) = 0) → D k f = 0) →
    ∀ {I : Type v} (X : I → V),
    (∃ C : Set V, IsCompact C ∧ ∀ i, ∃ y ∈ C, ∃ g : H, X i = g • y) →
    ∀ {Ω : Type t} (l : I → Filter Ω), (∀ i, (l i).NeBot) →
    ∀ (s : I → Ω → Finset K) (c : I → Ω → K → ℂ),
    (∀ i, ∀ U ∈ 𝓝 (X i), ∀ᶠ b in l i, ∀ k ∈ s i b, Z k ∈ U) →
    (∀ i (f : SchwartzBruhat V), ∃ z, Tendsto (fun b => ∑ k ∈ s i b, c i b k * D k f)
      (l i) (𝓝 z)) →
    ∃ J : I → Module.Dual ℂ (SchwartzBruhat V),
      (∀ i f, Tendsto (fun b => ∑ k ∈ s i b, c i b k * D k f) (l i) (𝓝 (J i f))) ∧
      OrbitNeighborhoodSupport H X J ∧
      (∀ L : AddSubgroup V, FiniteDimensional ℂ (periodSpan D L) →
        periodSpan J L ≤ periodSpan D L) ∧
      (HoweFinite D → HoweFinite J)

end Langlands.Endoscopy.LieTrace
