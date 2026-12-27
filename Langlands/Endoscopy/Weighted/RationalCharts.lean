import Langlands.Endoscopy.Weighted.NeutralFiber
import Langlands.Endoscopy.Weighted.DynamicLeviChart
import Langlands.Endoscopy.Weighted.IntervalNormalization

/-! # Compatible rational charts for the moving unit integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
open Langlands.Endoscopy.Weighted.LogGerm Langlands.AlgebraicGeometry.PointTopology
namespace Langlands.Endoscopy.Weighted.LeviRootRow.HeightOrbit
open GMFamily BasisRestriction Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t w z l m n
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G L₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] [IsAffine L₀.X.left] [LocallyOfFiniteType L₀.X.hom]
  {θ : G ≅ G} {C : Type t} [Group C] [TopologicalSpace C]
  {Λ : Type} [Fintype Λ] [SemilatticeSup Λ] [OrderBot Λ]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces Λ E} {H L : Λ} {T : LeviRootRow A H}
  {Ω I Δ : Type} [Fintype Ω] [Fintype I] [Fintype Δ] {S : Finset (I → ℤ)}
  {x : Ω → E} {χ : Ω → I → ℤ} {c : Ω → ℝ} {r : T.RootList L S x χ}
  {Z : Subgroup (rationalPoints G)} {dg : Measure (rationalPoints G)}
  {U : TwistedUnit (rationalTwist θ)} {M : OrbitMeasure dg Z}
  {K : TwistedHeightData (rationalTwist θ) U L₀ T.R (A.flat L)}

/-- Levi data matched to the neutral slice and the moving point. The two
quotient formulas use the same measure on the common stabilizer. -/
structure LeviData (O : T.HeightOrbit L F I U M) (D : NeutralSlice θ C)
    (P : K.DynamicChart) (S : Finset (I → ℤ)) where
  heights : O.height = K.height
  B : Subgroup (rationalPoints L₀)
  dm : Measure (rationalPoints L₀)
  haar : dm.IsHaarMeasure
  outer : OrbitMeasure dg (RationalPoint.levi P.cochar)
  inner : OrbitMeasure dm B
  measures : OuterMeasures outer P.j M inner
  Y : Type t
  [top : TopologicalSpace Y]
  [hausdorff : T2Space Y]
  [locallyCompact : LocallyCompactSpace Y]
  π : rationalPoints L₀ → Y
  continuous : Continuous π
  invariant : ∀ g y, π ((TwistedSpace.ofAut K.θ).conj g y) = π y
  classes : ∀ x y, π x = π y →
    Equisingular (Dynamic.centralizer P.cochar) (adjointAt θ (K.incl x)) →
    Equisingular (Dynamic.centralizer P.cochar) (adjointAt θ (K.incl y))
  b : Torus F I → rationalPoints L₀
  central : ∀ h, b h ∈ Subgroup.center (rationalPoints L₀)
  fixed : ∀ h, K.θ (b h) = b h
  tends : Tendsto b (𝓝[positions F S] 1) (𝓝 1)
  weights : ShiftWeights (RingHom.id F) (Dynamic.centralizer P.cochar)
    (fun y => adjointAt θ (K.incl y)) (fun h => G.innerIso (K.embedM (b h))) S
  y₀ : rationalPoints L₀
  semisimple : D.s = K.incl y₀
  p : rationalPoints L₀
  base : D.embed D.u = K.incl p
  moving : ∀ᶠ h in 𝓝[positions F S] 1, O.p h = K.incl (b h * p)
  integrable : ∀ f : SchwartzBruhat (rationalPoints L₀), Integrable (fun x : LeftQuotient B =>
    f ((TwistedSpace.ofAut K.θ).conj x.out p) * (O.ω (P.j x.out).val : ℂ)) inner.ν

attribute [instance] LeviData.top LeviData.hausdorff LeviData.locallyCompact

variable [CharZero F] {O : T.HeightOrbit L F I U M} {D : NeutralSlice θ C}
  {P : K.DynamicChart} [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C]
  [T2Space C] [LocallyCompactSpace C] [SecondCountableTopology C]

namespace LeviData

theorem charts (W : O.LeviData D P S) (N : O.NeutralData.{t,w,z,l,m,n} r c D Δ)
    (fiberLaw : RelativeFiberStatement.{t,w,t,t,t,z,l,m,n}) (hs : SeparatesConstants F S)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ) :
    (O.deformation r c).HasCharts.{t,max t m,w,t,t,z} := by
  obtain ⟨a,ha⟩ := P.contraction
  refine ⟨rationalPoints L₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, C, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RationalPoint.levi P.cochar, neutralPoints D.model.i, W.B, N.J, W.dm, W.haar, N.dc, N.haar,
    W.outer, P.j, W.inner, W.measures, N.outer, D.q, N.inner, N.measures,
    rationalPoints L₀, inferInstance, inferInstance, TwistedSpace.ofAut K.θ,
    W.Y, W.top, W.hausdorff, W.locallyCompact, W.π, K.incl, W.p, W.b,
    RationalPoint.unipotent P.cochar, a, rationalTwist_isTopological θ, P.topological,
    W.continuous, W.invariant, P.left, P.right, ha, P.factor, W.central,
    W.moving.and (P.isolation W.π W.classes W.b W.weights W.p), W.integrable, ?_, ?_⟩
  · refine ⟨K.leviHeight, K.leviHeight_integral _ (Subgroup.one_mem _), ?_⟩
    intro y g k hk Q hQ
    change O.height ((P.j y).val * g * k) Q = K.leviHeight y + O.height g Q
    rw [W.heights, P.map, K.height_mul hQ y g hk]
  · let τ := fun h => (P.j (W.b h)).val
    have ht : Tendsto τ (𝓝[positions F S] 1) (𝓝 1) := by
      have he : Continuous (fun y => (P.j y).val) := continuous_subtype_val.comp P.j.continuous
      simpa only [Function.comp_def, τ, map_one, Subgroup.coe_one] using (he.tendsto 1).comp W.tends
    apply N.chart fiberLaw hs hG hθ ht
    filter_upwards [W.moving] with h hh
    rw [W.semisimple, W.base, hh]
    exact ⟨P.centralizes (W.central h) (W.fixed h) W.y₀, P.left (W.b h) W.p⟩

theorem onOrbit [dg.IsHaarMeasure] (W : O.LeviData D P S) (N : O.NeutralData.{t,w,z,l,m,n} r c D Δ)
    (fiberLaw : RelativeFiberStatement.{t,w,t,t,t,z,l,m,n}) (hs : SeparatesConstants F S)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    {J : ↥(segment L H) → Torus F I → ℂ}
    (hj : ∀ R, ∀ᶠ h in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) h (J R h)) :
    r.OnOrbit.{t,max t m,w,t,t,z} c J :=
  ⟨rationalPoints G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rationalPoints G, inferInstance, inferInstance,
    rationalTwist θ, U, Z, dg, inferInstance, M, O, W.charts N fiberLaw hs hG hθ, hj⟩

end LeviData
end Langlands.Endoscopy.Weighted.LeviRootRow.HeightOrbit
