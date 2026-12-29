import Langlands.Endoscopy.Weighted.ProjectedTests

/-! # An ordinary form from the measured orbits of a Levi interval -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm LeviRootRow BasisRestriction Unramified

universe t v w s m y z
variable {G X : Type t} [Group G] [TopologicalSpace G] {B : TwistedSpace G X}
  {U : TwistedUnit B}

theorem TwistedUnit.map_ad (U : TwistedUnit B) :
    U.K.map (B.ad U.origin).toMonoidHom = U.K := by
  have he (g : G) : B.chart U.origin (B.ad U.origin g) = B.right U.origin g :=
    (B.chart U.origin).apply_symm_apply _
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h : B.right U.origin g ∈ (fun x => B.left x U.origin) '' (U.K : Set G) := by
      rw [U.normalizes]
      exact ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hjg⟩ := h
    exact ((B.chart U.origin).injective (show B.chart U.origin j =
      B.chart U.origin (B.ad U.origin g) from hjg.trans (he g).symm)) ▸ hj
  · intro hk
    have h : B.chart U.origin k ∈ B.right U.origin '' (U.K : Set G) := by
      rw [← U.normalizes]
      exact ⟨k, hk, rfl⟩
    obtain ⟨j, hj, hjk⟩ := h
    exact ⟨j, hj, (B.chart U.origin).injective ((he j).trans hjk)⟩

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} [dg.IsHaarMeasure]
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {A : Tests.{t,v}} {Y : Type s} [TopologicalSpace Y] {q : A.Index → Y} {O : OrbitalSpace A q}
  {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : LeviSpaces ι E} {L H : ι} {T : LeviRootRow V H}

/-- Choose one quotient and one height orbit at each basis distribution.
The ambient measure and twisted compact open are shared. -/
structure MeasuredIntervals (O : OrbitalSpace A q) (U : TwistedUnit B) (dg : Measure G)
    (F : Type t) [Field F] (S : Finset (I → ℤ)) (T : LeviRootRow V H) (L : ι) where
  mass : dg (U.K : Set G) = 1
  joins : ∀ i j, V.flat (i ⊔ j) = V.flat i ⊓ V.flat j
  measures : O.PointMeasures
  Z : O.RelevantOrbit → Subgroup G
  M : ∀ k, OrbitMeasure dg (Z k)
  orbit : ∀ k, T.HeightOrbit L F I U (M k)
  Ω : O.RelevantOrbit → Type
  [finite : ∀ k, Fintype (Ω k)]
  x : ∀ k, Ω k → E
  χ : ∀ k, Ω k → I → ℤ
  c : ∀ k, Ω k → ℝ
  roots : ∀ k, T.RootList L S (x k) (χ k)

namespace MeasuredIntervals
attribute [local instance] finite
variable (D : MeasuredIntervals O U dg F S T L)

def volume : UnitVolume G :=
  ⟨U.K, U.isOpen, U.isCompact, dg, inferInstance, D.mass⟩

def test (k : O.RelevantOrbit) :=
  (D.orbit k).intervalTest (D.roots k) (D.c k) D.joins

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- Use the mass of the chosen compact open as the measure coordinate. -/
def integrals : ShiftedIntegrals O G X F I L H where
  coefficient k R a := onFlat (V.relative R.val ⊓ (V.relative L)ᗮ) (D.x k)
    (weight (D.χ k) (D.c k) a)
  integral R a ν := ((ν (U.K : Set G)).toReal : ℂ) •
    (D.measures.extendValues (fun k => D.test k R a)).flip

omit [dg.IsHaarMeasure] in
theorem integral_basic (k : O.RelevantOrbit) (R : segment L H) (a : Torus F I) (f : X → ℂ) :
    D.integrals.integral R a dg f (D.measures.basicValue k) = D.test k R a f := by
  simp only [integrals, D.mass, ENNReal.toReal_one, Complex.ofReal_one, one_smul,
    LinearMap.flip_apply, OrbitalSpace.PointMeasures.extendValues_apply]

def unitSums := D.integrals.sums D.measures dg (U.test B)

omit [dg.IsHaarMeasure] in
theorem unitSums_eq (k : O.RelevantOrbit) :
    D.unitSums k = intervalSum V (D.x k) (D.χ k) (D.c k)
      (fun R a => D.test k R a (U.test B)) := by
  funext a
  unfold unitSums
  change ∑ R, D.integrals.coefficient k R a *
    D.integrals.integral R a dg (U.test B) (D.measures.basicValue k) = _
  exact Finset.sum_congr rfl fun R _ => congrArg (D.integrals.coefficient k R a * ·)
    (D.integral_basic k R a _)

section Construction
variable [NeBot (𝓝[positions F S] 1)]

def ordinary : Ordinary A :=
  D.measures.limitOrdinary (𝓝[positions F S] 1) D.volume B U.origin U.map_ad
    (D.integrals.sums D.measures)

theorem builds : ShiftedIntegrals.Builds (P := D.ordinary) D.measures D.integrals S :=
  D.integrals.builds_limit D.measures D.volume B U.origin U.map_ad S

theorem ordinary_r :
    D.ordinary.r = D.measures.limitForm (𝓝[positions F S] 1) D.unitSums := rfl

end Construction

variable [TopologicalSpace X] [T2Space X] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

def Charts : Prop :=
  ∀ k, ((D.orbit k).deformation (D.roots k) (D.c k)).HasCharts.{t,m,w,t,y,z}

omit [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] in
theorem onOrbit (h : D.Charts.{t,v,w,s,m,y,z}) (k : O.RelevantOrbit) :
    (D.roots k).OnOrbit.{t,m,w,t,y,z} (D.c k) (fun R a => D.test k R a (U.test B)) :=
  ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, X, inferInstance, inferInstance, B, U, D.Z k, dg,
    inferInstance, D.M k, D.orbit k, h k,
    (D.orbit k).ordinary_test (D.roots k) (D.c k) D.joins (h k)⟩

variable [CharZero F] [NeBot (𝓝[positions F S] 1)]

theorem normalized (h : D.Charts.{t,v,w,s,m,y,z}) (hs : SeparatesConstants F S)
    (k : O.RelevantOrbit) {J : ↥(segment L H) → Torus F I → ℂ}
    (hj : ∀ R, ∀ᶠ a in 𝓝[positions F S] 1, (D.orbit k).OrdinaryAt (V.flat R.val) a (J R a)) :
    (D.roots k).Normalized.{w,t,m,t,y,z} (D.c k) J (D.ordinary.r (D.measures.basicValue k)) := by
  have hc := (D.orbit k).common_test (D.roots k) (D.c k) D.joins (h k) hj
  obtain ⟨ho, he⟩ := hc.compare D.joins
  rw [D.ordinary_r]
  apply D.measures.normalized_of_shifted D.joins hs ho
  rw [D.measures.interpolate_apply, D.unitSums_eq]
  filter_upwards [he] with a ha
  exact Finset.sum_congr rfl fun R _ => congrArg (_ * ·) (ha R).symm

/-- The signed unit sum converges at every geometric distribution. -/
theorem tendsto (h : D.Charts.{t,v,w,s,m,y,z}) (hs : SeparatesConstants F S)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) {η : Dist A} (hη : η ∈ geometric A (classFilter q)) :
    Tendsto (D.measures.interpolate D.unitSums η) (𝓝[positions F S] 1) (𝓝 (D.ordinary.r η)) := by
  rw [D.ordinary_r]
  apply D.measures.limitForm_tendsto _ hu _ hη
  intro k
  rw [D.unitSums_eq]
  exact ⟨_, ((D.onOrbit h k).normalization D.joins hs).1⟩

/-- Other extensions of the same generic sums give the same unit form
on the geometric dual. Only comparisons at the chosen orbits are needed. -/
theorem independent (h : D.Charts.{t,v,w,s,m,y,z}) (hs : SeparatesConstants F S)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {W : Dist A →ₗ[ℂ] Torus F I → ℂ} {J : Form A}
    (he : ∀ k, W (D.measures.basicValue k) =ᶠ[𝓝[positions F S] 1] D.unitSums k)
    (ht : ∀ k, Tendsto (W (D.measures.basicValue k)) (𝓝[positions F S] 1)
      (𝓝 (J (D.measures.basicValue k))))
    {η : Dist A} (hη : η ∈ geometric A (classFilter q)) :
    D.ordinary.r η = J η := by
  apply D.measures.eq_on_geometric hu _ hη
  intro k
  have hk : D.measures.basicValue k ∈ geometric A (classFilter q) := by
    rw [← D.measures.span_basicValue hu]
    exact Submodule.subset_span (Set.mem_range_self k)
  have hd := D.tendsto h hs hu hk
  rw [D.measures.interpolate_apply] at hd
  exact tendsto_nhds_unique hd ((ht k).congr' (he k))

end MeasuredIntervals
end Langlands.Endoscopy.Weighted
