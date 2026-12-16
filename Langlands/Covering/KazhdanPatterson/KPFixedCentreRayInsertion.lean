import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayPower
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteSlices

/-! # Inserting a contracting test into a finite product of local traces -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Jacquet
open MeasureTheory HarmonicAnalysis Filter Conductor
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
    [MeasurableSpace σ.Extension]
local notation "B" => singletons (r+1)
local notation "t" => coverBlockScalarPower B σ n (kpRayScalar B)

/-- One bound on the open subgroup suffices for all positive exponents.
The support lies over actual regular powers, with split roots of the
specified valuations. -/
theorem kpContractingTest_regular_power (hn : (n : F) ≠ 0) (hp : Continuous (projection σ)) :
    ∃ W : OpenSubgroup σ.Extension, ∀ (μ : Measure σ.Extension) (J : OpenSubgroup σ.Extension)
      (hJ : IsCompact (J : Set σ.Extension)), J ≤ W → ∀ k : ℕ, 0 < k →
      Function.support (kpContractingTest μ J hJ t k) ⊆ kpRegularPowerLocus σ ∩
        {x | IsKPSplitRayPower n k (projection σ x)} := by
  obtain ⟨d, _, hs⟩ := kpContractingTest_power_level σ hn
  refine ⟨(principalLevelOpenSubgroup F r d).comap (projection σ) hp, ?_⟩
  intro μ J hJ hle k hk x hx
  obtain ⟨hsplit, _, hr⟩ := hs μ J hJ (fun _ hy => hle hy) hk hx
  refine ⟨⟨hr, ?_⟩, hsplit⟩
  obtain ⟨i, b, _, _, he⟩ := hsplit
  refine ⟨i⁻¹ * diagonalUnits b * i, ?_⟩
  rw [← he]
  simpa only [inv_inv] using (conj_pow (a := i⁻¹) (b := diagonalUnits b) (i := n)).symm

end Local

section Insert

variable {Q : Type} [DecidableEq Q] {H : Q → Type} [∀ v, TopologicalSpace (H v)]
    {Y : Finset Q} {w : Q}

/-- Insert the test `g` at `w`. On the other places keep the original tests. -/
def kpInsertTest (f : ∀ v : Y, SchwartzBruhat (H v.val)) (g : SchwartzBruhat (H w))
    (v : ↥(insert w Y)) : SchwartzBruhat (H v.val) :=
  if h : v.val = w then h.symm ▸ g else f ⟨v.val, (Finset.mem_insert.mp v.property).resolve_left h⟩

theorem kpInsertTest.at_new (f : ∀ v : Y, SchwartzBruhat (H v.val)) (g : SchwartzBruhat (H w)) :
    kpInsertTest f g ⟨w, Finset.mem_insert_self _ _⟩ = g := by
  simp [kpInsertTest]

theorem kpInsertTest.at_old (hw : w ∉ Y) (f : ∀ v : Y, SchwartzBruhat (H v.val))
    (g : SchwartzBruhat (H w)) (v : Y) :
    kpInsertTest f g ⟨v.val, Finset.mem_insert_of_mem v.property⟩ = f v := by
  have hn : v.val ≠ w := fun he => hw (he ▸ v.property)
  simp [kpInsertTest, hn]

theorem kpInsertTest.support (f : ∀ v : Y, SchwartzBruhat (H v.val)) (g : SchwartzBruhat (H w))
    {R : ∀ v, Set (H v)} (hf : ∀ v, Function.support (f v) ⊆ R v.val)
    (hg : Function.support g ⊆ R w) (v : ↥(insert w Y)) :
    Function.support (kpInsertTest f g v) ⊆ R v.val := by
  rcases v with ⟨v, hv⟩
  by_cases he : v = w
  · subst v
    rw [kpInsertTest.at_new]
    exact hg
  · simpa only [kpInsertTest, dite_eq_right he] using hf ⟨v, (Finset.mem_insert.mp hv).resolve_left he⟩

/-- The new trace is the last factor of the enlarged product. -/
theorem kpInsertTest.prod (hw : w ∉ Y) (f : ∀ v : Y, SchwartzBruhat (H v.val))
    (g : SchwartzBruhat (H w)) (d : ∀ v, SchwartzBruhat (H v) → ℂ) :
    (∏ v : ↥(insert w Y), d v.val (kpInsertTest f g v)) = (∏ v : Y, d v.val (f v)) * d w g := by
  let p (v : Q) := if hv : v ∈ insert w Y then d v (kpInsertTest f g ⟨v, hv⟩) else 1
  have he (v : ↥(insert w Y)) : p v.val = d v.val (kpInsertTest f g v) := dite_eq_left v.property
  have hy : (∏ v ∈ Y, p v) = ∏ v : Y, d v.val (f v) := by
    rw [Finset.prod_subtype Y (p := fun v => v ∈ Y) (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro v _
    rw [he ⟨v.val, Finset.mem_insert_of_mem v.property⟩, kpInsertTest.at_old hw f g v]
  have hx : p w = d w g := by rw [he ⟨w, Finset.mem_insert_self _ _⟩, kpInsertTest.at_new]
  calc
    _ = ∏ v ∈ insert w Y, p v := by
      rw [Finset.prod_subtype (insert w Y) (p := fun v => v ∈ insert w Y) (fun _ => Iff.rfl)]
      exact Finset.prod_congr rfl fun v _ => (he v).symm
    _ = _ := by rw [Finset.prod_insert hw, hx, hy, mul_comm]

end Insert

variable {I Q : Type} {H : Q → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)] [∀ v, LocallyCompactSpace (H v)]
    [∀ v, TotallyDisconnectedSpace (H v)] [∀ v, MeasurableSpace (H v)] [∀ v, BorelSpace (H v)]
    {U : Option I → Q → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (μ : ∀ v, Measure (H v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (H v) (U i v)) (hp : ∀ i v, IsAdmissible (π i v))
    (A : Option I → Prop) {Y : Finset Q}

/-- A single product identity for all places of a finite tensor. -/
def HasKPTraceProduct (f : ∀ v : Y, SchwartzBruhat (H v.val)) : Prop :=
  let t := fun i => if A i then ∏ v : Y, Character.distribution (μ v.val) (π i v.val)
    (hp i v.val) (f v) else 0
  HasSum (fun i => t (some i)) (t none)

/-- Interpret the extra place of a product identity as the varying ray
factor. The threshold for the identity can depend on the fixed tests. -/
theorem HasKPRestrictedRayComparison.of_insert [DecidableEq Q] {w : Q} (hw : w ∉ Y)
    (g : ℕ → SchwartzBruhat (H w)) (R : ∀ v, Set (H v))
    (h : ∀ f : ∀ v : Y, SchwartzBruhat (H v.val), (∀ v, Function.support (f v) ⊆ R v.val) →
      ∀ᶠ k in atTop, HasKPTraceProduct μ π hp A (kpInsertTest f (g k))) :
    HasKPRestrictedRayComparison (fun v : Y => μ v.val) (fun i (v : Y) => π i v.val)
      (fun i v => hp i v.val) (fun i k => Character.distribution (μ w) (π i w) (hp i w) (g k)) A
      (fun v => R v.val) := by
  intro f hf
  filter_upwards [h f hf] with k hk
  let d (i : Option I) (v : Q) := Character.distribution (μ v) (π i v) (hp i v)
  have he (i : Option I) : (if A i then ∏ v : ↥(insert w Y), d i v.val (kpInsertTest f (g k) v) else 0) =
      (if A i then ∏ v : Y, d i v.val (f v) else 0) * d i w (g k) := by
    rw [kpInsertTest.prod hw f (g k) (fun v => d i v), ite_mul, zero_mul]
  unfold d at he
  simpa only [HasKPTraceProduct, he] using hk

end Langlands.KazhdanPatterson
