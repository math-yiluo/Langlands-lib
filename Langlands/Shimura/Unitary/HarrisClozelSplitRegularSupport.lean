import Langlands.Shimura.Unitary.HarrisClozelSplitPair

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open scoped PlaceFactor

section General
variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ)
  (v : FinitePlacesAbove E q) (p : Langlands.Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.1.asIdeal] (hs : FiniteUnitary.IsSplitPlace E F v.1)
  {Δ : Type} [Ring Δ] [IsSimpleRing Δ] [Algebra (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]

local notation "Kp" => FiniteCompletion F p
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)
open scoped Classical
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

/-- The nonzero CM factors have regular twisted product, and the nonzero unitary
factor has regular projection, in a common central simple chart. -/
def HasSplitRegularSupport
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ) : Prop :=
  (∀ x y, φ p x * φ (conjFinitePlace E p) y ≠ 0 →
    IsRegularCompletionUnit Kp Δ (chart (x * divisionLocalInvolution D p y))) ∧
  ∀ y, f v.1 y ≠ 0 →
    IsRegularCompletionUnit Kp Δ (chart ((splitUnitaryFactorEquiv D v.1 p hs).symm y))

/-- A split place with regular support forces the two regularity conditions of
the global trace comparison. -/
theorem HasSplitRegularSupport.global (hG₀ : IsConnectedReductive G₀)
    {k : ℕ} (σ : Fin k ≃ FinitePlacesAbove E q) (i : Fin k)
    [hi : p.asIdeal.LiesOver (σ i).1.asIdeal] (hiS : FiniteUnitary.IsSplitPlace E F (σ i).1)
    (T : Finset (Global.FinitePlace ℚ)) (hq : q ∈ T)
    (φS : ∀ j, PlaceGroupPoints F Gd j → ℂ) (U : ∀ j, Subgroup (PlaceGroupPoints F Gd j))
    (Φ : AdelicGroupPoints F Gd → ℂ) (hΦ : IsAdelicFactorization F (divisionTestPlaces E F T) φS U Φ)
    (fT : ∀ j, PlaceGroupPoints ℚ G₀ j → ℂ) (W : ∀ j, Subgroup (PlaceGroupPoints ℚ G₀ j))
    (g : AdelicGroupPoints ℚ G₀ → ℂ) (hg : IsAdelicFactorization ℚ (Finset.univ.disjSum T) fT W g)
    {f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ}
    (hf : fT (.inr q) = finiteUnitaryProduct D q σ f)
    (h : HasSplitRegularSupport D q (σ i) p hiS t (fun w => φS (.inr w)) f) :
    HasRegularTwistedNormSupport D p t Φ ∧
      ∀ z : Γ₀, IsUnitaryContributingPoint D hG₀ g z →
        IsRegular F A ((rationalNormOneEquiv D z).val : Aˣ) := by
  have hmem : ∀ w : FinitePlacesAbove F (σ i).1, (.inr w.1 : Place F) ∈ divisionTestPlaces E F T := by
    intro w
    rw [inr_mem_divisionTestPlaces, finitePlacesAbove_under (σ i).1 w, finitePlacesAbove_under q (σ i)]
    exact hq
  let _ : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
  constructor
  · intro y hy
    rw [atPlace_mul_divisionAdelicInvolution_finite]
    apply h.1
    obtain ⟨_, hleft, _⟩ := hΦ.exists_exterior F Gd (hmem ⟨p, hi⟩)
    obtain ⟨_, hright, _⟩ := hΦ.exists_exterior F Gd
      (hmem ⟨_, FiniteUnitary.conjPlace_liesOver_of_liesOver (σ i).1 p⟩)
    apply mul_ne_zero
    · rw [hleft] at hy
      exact left_ne_zero_of_mul hy
    · rw [hright] at hy
      exact left_ne_zero_of_mul hy
  · apply isRegular_of_splitUnitarySupport D hG₀ q σ i p hiS t
      (Finset.inr_mem_disjSum.mpr hq) fT W g hg
    intro y hy
    rw [hf, finiteUnitaryProduct, primeProductTest_eq_mul _ _ i] at hy
    exact h.2 _ (left_ne_zero_of_mul hy)

end General
variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ)
  (v : FinitePlacesAbove E q) (p : Langlands.Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.1.asIdeal] (hs : FiniteUnitary.IsSplitPlace E F v.1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion F p) Δ] [IsTopologicalGroup Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩

variable (m : Measure Δˣ) [m.IsHaarMeasure]
  (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ)

variable [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  [T2Space Δˣ] [LocallyCompactSpace Δˣ] [TotallyDisconnectedSpace Δˣ]

omit [FiniteDimensional E A] in
/-- The regular product and convolution of an exceptional division pair give the
support conditions in the same chart. -/
theorem IsSplitChartPair.hasSplitRegularSupport
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ m ρ hρ)
    (h : IsSplitChartPair D q v p hs t m φ f test.factors) :
    HasSplitRegularSupport D q v p hs t φ f := by
  constructor
  · intro x y hxy
    rw [h.1, h.2.1] at hxy
    rw [_root_.map_mul]
    exact test.productRegularSupport _ _ hxy
  · intro y hy
    rw [h.2.2] at hy
    exact test.regularSupport hy

end Langlands.Shimura.HarrisClozel
