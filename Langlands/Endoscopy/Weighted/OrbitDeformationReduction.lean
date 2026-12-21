import Langlands.Endoscopy.Weighted.OrbitDeformation
import Langlands.Endoscopy.Weighted.RadicalTermsProof
import Langlands.Endoscopy.Weighted.ChamberWeightProof

/-! # Logarithmic products in an orbit chart and the signed Levi deformation -/

noncomputable section
open Classical Filter Topology CategoryTheory AlgebraicGeometry MeasureTheory Module
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight BasisRestriction

universe t m e

attribute [local instance] radicalTop radicalMeasurable

namespace LogChart

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F] {D : ℕ}

/-- The chart with the polynomial vectors listed by a tuple, all logarithms signed.
Compact set, measure, density and degree bound are those of the original chart. -/
def select (L : LogChart F D) {k : ℕ} (p : Fin k → L.Ω) : LogChart F D where
  J := L.J
  «ι» := L.ι
  Ω := Fin k
  κ := L.κ
  «μ» := L.μ
  K := L.K
  compact := L.compact
  «φ» := L.φ
  measurable := L.measurable
  bounded := L.bounded
  absolute := fun _ => false
  P := fun ω => L.P (p ω)
  degree := fun b ω => L.degree b (p ω)

theorem select_nonvanishing (L : LogChart F D) {k : ℕ} (p : Fin k → L.Ω) {b : L.J → F}
    (h : L.Nonvanishing b) : (L.select p).Nonvanishing b :=
  fun ω => h (p ω)

end LogChart

section Triple

variable {X N Y : Type*} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Y]
  {dx : Measure X} {du : Measure N} {dy : Measure Y}

/-- Successive integrability in the inner variable, the middle variable and the
outer variable, almost everywhere in the remaining ones. -/
def Successive (dy : Measure Y) (dx : Measure X) (du : Measure N) (f : Y → X → N → ℂ) :
    Prop :=
  (∀ᵐ y ∂dy, ∀ᵐ x ∂dx, Integrable (f y x) du) ∧
  (∀ᵐ y ∂dy, Integrable (fun x => ∫ n, f y x n ∂du) dx) ∧
  Integrable (fun y => ∫ x, ∫ n, f y x n ∂du ∂dx) dy

theorem Successive.const_mul {f : Y → X → N → ℂ} (hf : Successive dy dx du f) (c : ℂ) :
    Successive dy dx du (fun y x n => c * f y x n) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1.mono fun y hy => hy.mono fun x hx => hx.const_mul c,
    h2.mono fun y hy => ?_, ?_⟩
  · simpa only [integral_const_mul] using hy.const_mul c
  · simpa only [integral_const_mul] using h3.const_mul c

theorem triple_const_mul (f : Y → X → N → ℂ) (c : ℂ) :
    (∫ y, ∫ x, ∫ n, c * f y x n ∂du ∂dx ∂dy) = c * ∫ y, ∫ x, ∫ n, f y x n ∂du ∂dx ∂dy := by
  simp only [integral_const_mul]

theorem triple_sum {T : Type*} [Fintype T] (f : T → Y → X → N → ℂ)
    (hf : ∀ i, Successive dy dx du (f i)) :
    (∫ y, ∫ x, ∫ n, ∑ i, f i y x n ∂du ∂dx ∂dy) =
      ∑ i, ∫ y, ∫ x, ∫ n, f i y x n ∂du ∂dx ∂dy := by
  have h1 : ∀ᵐ y ∂dy, ∀ᵐ x ∂dx, ∀ i, Integrable (f i y x) du := by
    filter_upwards [eventually_all.2 fun i => (hf i).1] with y hy
    exact eventually_all.2 hy
  have h2 : ∀ᵐ y ∂dy, ∀ i, Integrable (fun x => ∫ n, f i y x n ∂du) dx :=
    eventually_all.2 fun i => (hf i).2.1
  rw [← integral_finsetSum _ fun i _ => (hf i).2.2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with y hy hy'
  rw [← integral_finsetSum _ fun i _ => hy' i]
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  exact integral_finsetSum _ fun i _ => hx i

theorem triple_congr {f g : Y → X → N → ℂ}
    (h : ∀ᵐ y ∂dy, ∀ᵐ x ∂dx, ∀ᵐ n ∂du, f y x n = g y x n) :
    (∫ y, ∫ x, ∫ n, f y x n ∂du ∂dx ∂dy) = ∫ y, ∫ x, ∫ n, g y x n ∂du ∂dx ∂dy := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  exact integral_congr_ae hx

end Triple

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}

namespace OrbitChart

variable {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)

theorem integrableAt_iff (w : C.Weight) (b : Torus F I) :
    C.IntegrableAt w b ↔ Successive C.dy C.dx C.du (fun y x n => C.pull b y x n * w b x n) :=
  Iff.rfl

theorem orbital_apply (w : C.Weight) (b : Torus F I) :
    C.orbital w b = R.factor b * ∫ y, ∫ x, ∫ n, C.pull b y x n * w b x n ∂C.du ∂C.dx ∂C.dy :=
  rfl

end OrbitChart

/-- Each product of logarithms is the weight of a radical term for the chart
listing the corresponding polynomial vectors, with all logarithms signed. -/
theorem orbitProducts : OrbitProductsStatement.{t,m} := by
  intro F _ _ _ _ _ I _ S R D C k p
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have hw : ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
      let z := C.θ (x, radicalChange R.χ (R.a b * C.ξ x) n)
      z ∈ (C.L.select p).K → C.product p b x n =
        (logWeight (C.L.select p).absolute
          (fun ω => (C.L.select p).norms (splitParameters b ∘ C.j) ω z) : ℂ) :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => rfl
  have hnv := C.L.select_nonvanishing p C.nonvanishing
  refine ⟨⟨R, C.X, C.mX, C.dx, C.sx, C.ξ, C.du, C.hu, C.su, C.Y, C.tY, C.cY, C.mY, C.oY,
    C.dy, C.fy, C.test, C.product p, C.L.select p, C.j, C.θ, C.u, C.compatible, C.coordinates,
    hnv, C.locallyConstant, C.support, hw, rfl⟩, ?_⟩
  have h := R.term_integrable_eq C.dx C.ξ C.du C.dy C.test (C.product p) (C.L.select p) C.j
    C.θ C.u C.compatible C.coordinates hnv C.locallyConstant C.support hw
  exact h.mono fun b hb => hb.1

/-- The reduction, assuming the chamber family property of the symmetric root
modification and the signed regrouping of the modified weight by intermediate Levis. -/
theorem orbitReduction_of (hroot : RootHullStatement.{e}) (hlevi : SignedLeviStatement.{e,t}) :
    OrbitReductionStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S R D C E _ _ _ Φ a hΦ ha A hA hint
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  obtain ⟨Y, hY⟩ := hA
  obtain ⟨c, hc⟩ := logExpansion E Φ a hΦ ha C.L.Ω Y
  have hprod := fun j : Fin (finrank ℝ (relativeSpace Φ a)) → C.L.Ω =>
    orbitProducts.{t,m} F I S R D C _ j
  refine ⟨∑ j, c j • C.orbital (C.product j),
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hprod j).1), ?_⟩
  refine eventually_nhdsWithin_iff.mp ?_
  filter_upwards [hY, hint, eventually_all.2 fun j => (hprod j).2] with b hb hib hpb
  have hpoint : ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
      ∑ L, (A.coefficient L).value b * (C.pull b y x n * A.weight L b x n) =
        ∑ j, c j * (C.pull b y x n * C.product j b x n) := by
    filter_upwards [hb] with y hy
    filter_upwards [hy] with x hx
    filter_upwards [hx] with n hn
    by_cases h0 : C.pull b y x n = 0
    · simp [h0]
    obtain ⟨H, z, hH, hG, hmod⟩ := hn h0
    have hsl := hlevi E Φ a hΦ ha H hH (fun L => A.G L b x n) hG A.Ω I A.α A.roots A.χ A.c S
      A.allowed F b
    have hfam := (hroot E Φ a hΦ ha H hH A.Ω A.α A.roots (parameters A.χ A.c b)).1
    have hlog := hc (C.values b x n) (modified a H A.α (parameters A.χ A.c b)) z hfam hmod
    have key : ∑ L, (A.coefficient L).value b * twistedWeight Φ L.val (A.G L b x n) =
        ∑ j, c j * (logWeight (fun _ => false) (C.values b x n ∘ j) : ℂ) :=
      hsl.symm.trans hlog
    calc ∑ L, (A.coefficient L).value b * (C.pull b y x n * A.weight L b x n)
        = C.pull b y x n * ∑ L, (A.coefficient L).value b *
            twistedWeight Φ L.val (A.G L b x n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          simp only [OrbitChart.LeviData.weight]
          ring
      _ = C.pull b y x n * ∑ j, c j * (logWeight (fun _ => false) (C.values b x n ∘ j) : ℂ) := by
          rw [key]
      _ = ∑ j, c j * (C.pull b y x n * C.product j b x n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [OrbitChart.product]
          ring
  have hl : ∀ L, Successive C.dy C.dx C.du
      (fun y x n => (A.coefficient L).value b * (C.pull b y x n * A.weight L b x n)) :=
    fun L => ((C.integrableAt_iff _ b).1 (hib L)).const_mul _
  have hr : ∀ j, Successive C.dy C.dx C.du
      (fun y x n => c j * (C.pull b y x n * C.product j b x n)) :=
    fun j => ((C.integrableAt_iff _ b).1 (hpb j)).const_mul _
  calc A.deformation b
      = ∑ L, R.factor b * ∫ y, ∫ x, ∫ n, (A.coefficient L).value b *
          (C.pull b y x n * A.weight L b x n) ∂C.du ∂C.dx ∂C.dy := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [OrbitChart.orbital_apply, triple_const_mul]
        ring
    _ = R.factor b * ∫ y, ∫ x, ∫ n, ∑ L, (A.coefficient L).value b *
          (C.pull b y x n * A.weight L b x n) ∂C.du ∂C.dx ∂C.dy := by
        rw [triple_sum _ hl, Finset.mul_sum]
    _ = R.factor b * ∫ y, ∫ x, ∫ n, ∑ j, c j *
          (C.pull b y x n * C.product j b x n) ∂C.du ∂C.dx ∂C.dy := by
        rw [triple_congr hpoint]
    _ = (∑ j, c j • C.orbital (C.product j)) b := by
        rw [triple_sum _ hr, Finset.mul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, OrbitChart.orbital_apply, triple_const_mul]
        ring

end Langlands.Endoscopy.Weighted.Unramified
