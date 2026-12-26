import Langlands.Endoscopy.Weighted.UnitLeviIndex
import Langlands.Endoscopy.Weighted.UnitIntegralGraph
import Langlands.Endoscopy.Weighted.MovingUnitProof

/-! # A Levi interval of unit values from two quotient charts -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted
open GMFamily BasisRestriction Unramified
open scoped RealInnerProductSpace

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z w
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}

namespace Unramified.UnitDeformation
variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X}
  {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B} {P : MovingOrbit F I B Z}
  {R : OrbitMeasure dg Z}

/-- A contracting parabolic chart for the moving class and a compact quotient
chart for the fibers of the modified integral, sharing the measure on `Z`. -/
def HasCharts (D : UnitDeformation.{t,e,v} S P U R) : Prop :=
  ∃ (M : Type t) (_ : Group M) (_ : TopologicalSpace M) (_ : IsTopologicalGroup M) (_ : T2Space M)
    (_ : LocallyCompactSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SecondCountableTopology M)
    (C : Type t) (_ : Group C) (_ : TopologicalSpace C) (_ : IsTopologicalGroup C) (_ : T2Space C)
    (_ : LocallyCompactSpace C) (_ : MeasurableSpace C) (_ : BorelSpace C) (_ : SecondCountableTopology C)
    (L H : Subgroup G) (A : Subgroup M) (J : Subgroup C)
    (dm : Measure M) (_ : dm.IsHaarMeasure) (dc : Measure C) (_ : dc.IsHaarMeasure)
    (OL : OrbitMeasure dg L) (j : M ≃ₜ* L) (ML : OrbitMeasure dm A) (_ : OuterMeasures OL j R ML)
    (OH : OrbitMeasure dg H) (q : C ≃ₜ* H) (CH : OrbitMeasure dc J) (_ : OuterMeasures OH q R CH)
    (Y : Type v) (_ : TopologicalSpace Y) (_ : T2Space Y) (V : TwistedSpace M Y)
    (A₀ : Type t) (_ : TopologicalSpace A₀) (_ : T2Space A₀) (_ : LocallyCompactSpace A₀)
    (π : Y → A₀) (ι : Y → X) (p : Y) (b : Torus F I → M) (N : Subgroup G) (a : G),
    B.IsTopological ∧ V.IsTopological ∧ Continuous π ∧ (∀ g x, π (V.conj g x) = π x) ∧
    (∀ g x, ι (V.left g x) = B.left (j g).val (ι x)) ∧
    (∀ g x, ι (V.right x g) = B.right (ι x) (j g).val) ∧
    ContractingRadical B ι N a ∧
    (∀ g : G, ∃ l ∈ L, ∃ n ∈ N, ∃ k ∈ U.K, g = l * n * k) ∧
    (∀ h, b h ∈ Subgroup.center M) ∧
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = ι (V.left (b h) p) ∧
      IsolatedRadical B ι N π (π (V.left (b h) p))) ∧
    (∀ f : SchwartzBruhat Y, Integrable (fun x : LeftQuotient A =>
      f (V.conj x.out p) * (P.ω (j x.out).val : ℂ)) ML.ν) ∧
    (∃ d : M → D.a, d 1 = 0 ∧ ∀ l g k, k ∈ U.K → ∀ Q ∈ parabolics D.Φ D.a,
      D.H ((j l).val * g * k) Q = d l + D.H g Q) ∧
    ∃ T : Set (LeftQuotient H), IsCompact T ∧
    (∀ᶠ h in 𝓝[positions F S] 1, ∀ g, P.f (B.conj g (P.p h)) ≠ 0 → leftQuotientMap H g ∈ T) ∧
    ∀ g, leftQuotientMap H g ∈ T →
      ∃ f ∈ Submodule.span ℂ (parabolicTerms.{t,m,e,t,y,t,z} S J CH.ν P.δ),
        ∀ᶠ h in 𝓝[positions F S] 1, outerFiber q (P.integrand h) g = f h

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [dg.IsHaarMeasure]
  [T2Space X] {D : UnitDeformation.{t,e,v} S P U R}

/-- The two chart estimates put the generic family and the limit of the
single modified integral in the same graph. -/
theorem HasCharts.pair (h : D.HasCharts.{t,m,e,v,y,z}) {Ξ : Type}
    (i : Ξ ≃ ↥(leviSpaces D.Φ D.a)) {k J' : Ξ → Torus F I → ℂ} {u : ℂ}
    (hu : u = limUnder (𝓝[positions F S] 1) (P.integral R.ν))
    (hk : ∀ r a, k r a = (D.coefficient (i r)).value a)
    (hj : ∀ r, GenericEq S (J' r) (D.value (i r))) :
    (J', u) ∈ unitIntegralPairs.{t,m,e,v,y,z} S k := by
  obtain ⟨M, _, _, _, _, _, _, _, _, C, _, _, _, _, _, _, _, _, L, H, A, J, dm, _, dc, _,
    OL, j, ML, W, OH, q, CH, W', Y, _, _, V, A₀, _, _, _, π, ι, p, b, N, a,
    hB, hV, hπ, hc, hl, hr, hN, hi, hb, hp, hint, hd, T, hT, hs, hex⟩ := h
  obtain ⟨hIA, hOut, -⟩ := movingUnitTerm.{t,m,e,v,y,z,t,v,t} F I S W W' D V π ι p b N a
    hB hV hπ hc hl hr hN hi hb hp hint hd T hT hs hex
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, X, B, U, Z, H, dg, inferInstance, R, P, D, i.symm,
    OH, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, J, dc, inferInstance, CH, q, W', hOut, hIA, hu, ?_⟩
  intro V'
  obtain ⟨r, rfl⟩ := i.surjective V'
  rw [Equiv.symm_apply_apply]
  exact ⟨Eventually.of_forall (fun a _ => hk r a), hj r⟩

end Unramified.UnitDeformation

namespace LeviRootRow
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {T : LeviRootRow A H} {Ω : Type} [Fintype Ω]

/-- Realize the ordinary values on one interval from a single moving point.
The normalization at the starting Levi is on the modified integrand. -/
def MovingValues (T : LeviRootRow A H) (L : ι) (S : Finset (I → ℤ))
    (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ) (J : ↥(segment L H) → Torus F I → ℂ) (u : ℂ) : Prop :=
  ∃ (G : Type t) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
    (_ : SecondCountableTopology G) (X : Type v) (_ : TopologicalSpace X) (_ : T2Space X)
    (B : TwistedSpace G X) (U : TwistedUnit B) (Z : Subgroup G) (dg : Measure G)
    (_ : dg.IsHaarMeasure) (M : OrbitMeasure dg Z) (P : MovingOrbit F I B Z)
    (D : UnitDeformation.{t,e,v} S P U M) (b : D.LeviEmbedding T L),
    Nonempty (b.RootMap x χ c) ∧ D.HasCharts.{t,m,e,v,y,z} ∧
    u = limUnder (𝓝[positions F S] 1) (P.integral M.ν) ∧
    ∀ R, GenericEq S (J R) (D.value (b.equiv R))

/-- The geometric indices may be relabeled, for instance by distinguishing
one summand for the bottom Levi. -/
theorem MovingValues.pair {x : Ω → E} {χ : Ω → I → ℤ} {c : Ω → ℝ}
    {J : ↥(segment L H) → Torus F I → ℂ} {u : ℂ}
    (h : T.MovingValues.{t,m,e,v,y,z,w} L S x χ c J u) {Ξ : Type}
    (i : Ξ ≃ ↥(segment L H)) {k J' : Ξ → Torus F I → ℂ}
    (hk : ∀ r a, k r a = onFlat (A.relative (i r) ⊓ (A.relative L)ᗮ) x (weight χ c a))
    (hj : ∀ r, J' r = J (i r)) : (J', u) ∈ unitIntegralPairs.{t,m,e,v,y,z} S k := by
  obtain ⟨G, _, _, _, _, _, _, _, _, X, _, _, B, U, Z, dg, _, M, P, D, b, ⟨p⟩, hc, hu, hv⟩ := h
  apply hc.pair (i.trans b.equiv) hu
  · exact fun r a => (hk r a).trans (p.coefficient_eq (i r) a).symm
  · intro r
    rw [hj]
    exact hv (i r)

end LeviRootRow
end Langlands.Endoscopy.Weighted
