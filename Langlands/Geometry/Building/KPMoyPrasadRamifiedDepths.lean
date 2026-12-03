import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadLeftContinuity
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice

/-! # Integral depth windows for ramified Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Sufficiently fine grids contain ordered depths in both left windows, with the larger
integer depth at most twice the smaller. -/
theorem exists_integral_depths_in_left_windows {a r b s : ℝ≥0}
    (ha : a < r) (hb : b < s) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    ∃ E : ℕ, ∀ e : ℕ, E ≤ e →
      ∃ n m : ℕ, 0 < n ∧ n ≤ m ∧ m ≤ 2 * n ∧
        (e : ℝ≥0) * a < n ∧ (n : ℝ≥0) ≤ e * r ∧
        (e : ℝ≥0) * b < m ∧ (m : ℝ≥0) ≤ e * s := by
  have haR : (a : ℝ) < r := by exact_mod_cast ha
  have hbR : (b : ℝ) < s := by exact_mod_cast hb
  have hrsR : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hsR : (s : ℝ) ≤ 2 * r := by exact_mod_cast hs
  let δ : ℝ := min ((r : ℝ) - a) (((s : ℝ) - b) / 2)
  have hδ : 0 < δ := lt_min (sub_pos.mpr haR) (by linarith)
  obtain ⟨E, hE⟩ := exists_nat_gt (1 / δ)
  refine ⟨E, fun e he => ?_⟩
  have heR : (E : ℝ) ≤ e := by exact_mod_cast he
  have hscale : 1 < (e : ℝ) * δ := (div_lt_iff₀ hδ).mp (hE.trans_le heR)
  have hnearR : 1 < (e : ℝ) * ((r : ℝ) - a) :=
    hscale.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg e))
  have hnearS : 1 < (e : ℝ) * (((s : ℝ) - b) / 2) :=
    hscale.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg e))
  let n : ℕ := ⌊(e : ℝ) * (r : ℝ)⌋₊
  let q : ℕ := ⌊(e : ℝ) * (s : ℝ)⌋₊
  let m := min q (2 * n)
  have hn : (n : ℝ) ≤ (e : ℝ) * (r : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg e) r.coe_nonneg)
  have hq : (q : ℝ) ≤ (e : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg e) s.coe_nonneg)
  have hn' : (e : ℝ) * (r : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq' : (e : ℝ) * (s : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hna : (e : ℝ) * (a : ℝ) < n := by linarith [mul_sub (e : ℝ) (r : ℝ) (a : ℝ)]
  have hnq : n ≤ q := Nat.floor_mono (mul_le_mul_of_nonneg_left hrsR (Nat.cast_nonneg e))
  have hnm : n ≤ m := le_min hnq (by omega)
  have hmn : m ≤ 2 * n := min_le_right _ _
  have hm : (m : ℝ) ≤ (e : ℝ) * (s : ℝ) :=
    (Nat.cast_le.mpr (min_le_left q (2 * n))).trans hq
  have hmb : (e : ℝ) * (b : ℝ) < m := by
    change (e : ℝ) * (b : ℝ) < (min q (2 * n) : ℕ)
    push_cast
    apply lt_min
    · linarith only [hnearS, hq', mul_div_assoc (e : ℝ) ((s : ℝ) - b) 2,
        mul_sub (e : ℝ) (s : ℝ) (b : ℝ)]
    · have hdouble := mul_le_mul_of_nonneg_left hsR (Nat.cast_nonneg e)
      nlinarith only [hnearS, hn', hdouble, mul_div_assoc (e : ℝ) ((s : ℝ) - b) 2,
        mul_sub (e : ℝ) (s : ℝ) (b : ℝ)]
  have hn0 : (0 : ℝ) < n := (mul_nonneg (Nat.cast_nonneg e) a.coe_nonneg).trans_lt hna
  exact ⟨n, m, by exact_mod_cast hn0, hnm, hmn, by exact_mod_cast hna, by exact_mod_cast hn,
    by exact_mod_cast hmb, by exact_mod_cast hm⟩

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

/-- An interval of left constancy for the positive-depth group is also an interval of left
constancy for the Lie lattice. -/
theorem moyPrasadDepth_exists_left_const {r : ℝ≥0} (hr : 0 < r) :
    ∃ a < r, ∀ t : ℝ≥0, a < t → t ≤ r →
      B.minimalCongruentMoyPrasad hT x t = B.minimalCongruentMoyPrasad hT x r ∧
        B.moyPrasadDepthLie hT x t = B.moyPrasadDepthLie hT x r := by
  obtain ⟨a, ha, hconst⟩ := B.minimalCongruentMoyPrasad_exists_left_const hT x hr
  refine ⟨a, ha, fun t hat htr => ⟨hconst t hat htr, ?_⟩⟩
  let M := B.moyPrasadDepthModel hT x t
  let N := B.moyPrasadDepthModel hT x r
  exact IntegralModel.lieLattice_eq_of_integralPoints_eq
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    M.smooth N.smooth (M.points_eq.trans ((hconst t hat htr).trans N.points_eq.symm))

end MaximalUnramified.BuildingData

/-- Two apartment presentations admit simultaneous left depth windows with endpoints
in the integral congruence range after scaling. -/
def MoyPrasadIntegralDepthWindowStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (x : B.Apartment) (x' : B'.Apartment) (r s : ℝ≥0),
    0 < r → r ≤ s → s ≤ 2 * r →
    let sameDepths := fun t v : ℝ≥0 =>
      B.minimalCongruentMoyPrasad hT x t = B.minimalCongruentMoyPrasad hT x v ∧
      B.moyPrasadDepthLie hT x t = B.moyPrasadDepthLie hT x v ∧
      B'.minimalCongruentMoyPrasad hT' x' t = B'.minimalCongruentMoyPrasad hT' x' v ∧
      B'.moyPrasadDepthLie hT' x' t = B'.moyPrasadDepthLie hT' x' v
    ∃ E : ℕ, ∀ e : ℕ, E ≤ e →
      0 < e ∧ ∃ n m : ℕ, 0 < n ∧ n ≤ m ∧ m ≤ 2 * n ∧
        MoyPrasadCongruenceRange n m ∧ (n : ℝ≥0) / e ≤ r ∧ (m : ℝ≥0) / e ≤ s ∧
        (∀ t ∈ Set.Icc ((n : ℝ≥0) / e) r, sameDepths t r) ∧
        (∀ t ∈ Set.Icc ((m : ℝ≥0) / e) s, sameDepths t s)

theorem moyPrasadIntegralDepthWindow : MoyPrasadIntegralDepthWindowStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' x x' r s hr hrs hs
  have window (v : ℝ≥0) (hv : 0 < v) :
      ∃ a < v, ∀ t : ℝ≥0, a < t → t ≤ v →
        B.minimalCongruentMoyPrasad hT x t = B.minimalCongruentMoyPrasad hT x v ∧
        B.moyPrasadDepthLie hT x t = B.moyPrasadDepthLie hT x v ∧
        B'.minimalCongruentMoyPrasad hT' x' t = B'.minimalCongruentMoyPrasad hT' x' v ∧
        B'.moyPrasadDepthLie hT' x' t = B'.moyPrasadDepthLie hT' x' v := by
    obtain ⟨a, ha, h⟩ := B.moyPrasadDepth_exists_left_const hT x hv
    obtain ⟨a', ha', h'⟩ := B'.moyPrasadDepth_exists_left_const hT' x' hv
    refine ⟨max a a', max_lt ha ha', fun t ht htv => ?_⟩
    obtain ⟨hgroup, hlie⟩ := h t ((le_max_left a a').trans_lt ht) htv
    exact ⟨hgroup, hlie, h' t ((le_max_right a a').trans_lt ht) htv⟩
  obtain ⟨a, ha, hwindowR⟩ := window r hr
  obtain ⟨b, hb, hwindowS⟩ := window s (hr.trans_le hrs)
  obtain ⟨E, hgrid⟩ := exists_integral_depths_in_left_windows ha hb hrs hs
  refine ⟨max E 1, fun e he => ?_⟩
  have he₀ : 0 < e := (le_max_right E 1).trans he
  have hePos : (0 : ℝ≥0) < e := by exact_mod_cast he₀
  obtain ⟨n, m, hn, hnm, hm, hna, hnr, hmb, hms⟩ := hgrid e ((le_max_left E 1).trans he)
  have hna' : a < (n : ℝ≥0) / e := (lt_div_iff₀ hePos).mpr (by rwa [mul_comm])
  have hmb' : b < (m : ℝ≥0) / e := (lt_div_iff₀ hePos).mpr (by rwa [mul_comm])
  have hnr' : (n : ℝ≥0) / e ≤ r := (div_le_iff₀ hePos).mpr (by rwa [mul_comm])
  have hms' : (m : ℝ≥0) / e ≤ s := (div_le_iff₀ hePos).mpr (by rwa [mul_comm])
  have hrange : MoyPrasadCongruenceRange n m := by
    refine ⟨0, n, zero_lt_one, hn, (zero_add _).symm, ?_⟩
    rw [zero_add]
    exact_mod_cast hm
  exact ⟨he₀, n, m, hn, hnm, hm, hrange, hnr', hms',
    fun t ht => hwindowR t (hna'.trans_le ht.1) ht.2,
    fun t ht => hwindowS t (hmb'.trans_le ht.1) ht.2⟩

end Langlands.Geometry.Building
