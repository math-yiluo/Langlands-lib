import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceField
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeUnitSums

/-! # Shell integrals at a finite place as sums over global representatives -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open MeasureTheory
open NumberField IsDedekindDomain Langlands.Global KTheory
open GlobalClassFieldTheory.Reciprocity
open KPRankTwoGaussPrime
open KPRankTwoGaussFactor (mk_residueLift)

attribute [local instance] placeValuativeRel placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (Langlands.Global.FinitePlace K)) K

/-- The field is dense in its completion at a finite place. -/
theorem denseRange_algebraMap (v : Langlands.Global.FinitePlace K) :
    DenseRange (algebraMap K (placeCompletion K (.inl v))) := by
  have h : DenseRange (fun z : K => (((WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm z :
      WithAbs (HeightOneSpectrum.adicAbv K v)) : (HeightOneSpectrum.adicAbv K v).Completion)) :=
    UniformSpace.Completion.denseRange_coe.comp
      (WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  exact h

variable {S : Finset (Langlands.Global.FinitePlace K)} {v : Langlands.Global.FinitePlace K}

theorem ord_algebraMap_residueLift {e : ℕ} (he : 1 ≤ e) (hv : v ∉ S)
    (y : {y : R[S] ⧸ valIdeal S v hv e // IsUnit y}) :
    FML.ord (placeCompletion K (.inl v))
      (algebraMap K (placeCompletion K (.inl v)) (KPRankTwoGaussFactor.residueLift y.1 : K)) = 0 :=
  (valuation_eq_one_iff_ord' v).mp (valuation_residueLift he y.2)

theorem le_ord_algebraMap_sub_of_mk_eq {e : ℕ} (hv : v ∉ S) {a b : R[S]}
    (h : Ideal.Quotient.mk (valIdeal S v hv e) a = Ideal.Quotient.mk (valIdeal S v hv e) b) :
    ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
      (algebraMap K (placeCompletion K (.inl v)) ((a : K) - (b : K))) := by
  rw [Ideal.Quotient.eq, mem_valIdeal] at h
  exact (valuation_le_iff_ord' v (e : ℤ)).mp h

theorem mk_eq_of_le_ord_algebraMap_sub {e : ℕ} (hv : v ∉ S) {a b : R[S]}
    (h : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
      (algebraMap K (placeCompletion K (.inl v)) ((a : K) - (b : K)))) :
    Ideal.Quotient.mk (valIdeal S v hv e) a = Ideal.Quotient.mk (valIdeal S v hv e) b := by
  rw [Ideal.Quotient.eq, mem_valIdeal]
  exact (valuation_le_iff_ord' v (e : ℤ)).mpr h

variable [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
  (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]

/-- **Global representatives for a shell.** If `f` is invariant on the shell of order `k` under
translation by the lattice of order `k + e`, and `t₀ ∈ K` has order `k`, then the integral of `f`
over the shell is the volume of that lattice times the sum of `f(t₀ d)` over representatives
`d ∈ R[S]` of the units modulo the `e`-th power of the prime. -/
theorem setIntegral_ordShell_eq_unitSum (hv : v ∉ S) {k : ℤ} {e : ℕ} (he : 1 ≤ e) {t₀ : K}
    (ht₀ : FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) t₀) =
      ((k : ℤ) : WithTop ℤ))
    (f : placeCompletion K (.inl v) → ℂ)
    (hf : ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice (placeCompletion K (.inl v)) (k + e),
      f (x + w) = f x) :
    ∫ x in ordShell k, f x ∂μ =
      μ.real (FML.lattice (placeCompletion K (.inl v)) (k + e) : Set _) *
        unitSum S v hv e (fun d => f (algebraMap K (placeCompletion K (.inl v)) (t₀ * d))) := by
  classical
  let Y := {y : R[S] ⧸ valIdeal S v hv e // IsUnit y}
  let _ : Fintype Y := Fintype.ofFinite Y
  let rep : Y → (placeCompletion K (.inl v)) := fun y => algebraMap K (placeCompletion K (.inl v)) (t₀ * (KPRankTwoGaussFactor.residueLift y.1 : K))
  let cell : Y → Set (placeCompletion K (.inl v)) := fun y => (fun x => x + -rep y) ⁻¹' (FML.lattice (placeCompletion K (.inl v)) (k + e) : Set (placeCompletion K (.inl v)))
  have ht₀0 : t₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, FML.ord_zero] at ht₀
    exact WithTop.top_ne_coe ht₀
  have hrep : ∀ y : Y, rep y ∈ ordShell k := by
    intro y
    change FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) (t₀ * (KPRankTwoGaussFactor.residueLift y.1 : K))) = _
    rw [map_mul, FML.ord_mul, ht₀, ord_algebraMap_residueLift he hv y, add_zero]
  have hke : ∀ w ∈ FML.lattice (placeCompletion K (.inl v)) (k + e), ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) w := by
    intro w hw
    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hw
  have hcell_mem : ∀ y : Y, ∀ x ∈ cell y, x - rep y ∈ FML.lattice (placeCompletion K (.inl v)) (k + e) := by
    intro y x hx
    have hx' : x + -rep y ∈ FML.lattice (placeCompletion K (.inl v)) (k + e) := hx
    rwa [← sub_eq_add_neg] at hx'
  have hsub : ∀ y : Y, cell y ⊆ ordShell k := by
    intro y x hx
    have h := ord_add_eq_of_lt (hrep y) (hke _ (hcell_mem y x hx))
    rwa [add_sub_cancel] at h
  have hcover : ordShell k ⊆ ⋃ y, cell y := by
    intro x hx
    have hx' : FML.ord (placeCompletion K (.inl v)) x = ((k : ℤ) : WithTop ℤ) := hx
    have ht₀P : algebraMap K (placeCompletion K (.inl v)) t₀ ≠ 0 := (map_ne_zero _).mpr ht₀0
    set u := x / algebraMap K (placeCompletion K (.inl v)) t₀ with hudef
    have hu : FML.ord (placeCompletion K (.inl v)) u = 0 := by
      rw [hudef, div_eq_mul_inv, FML.ord_mul, (FML.ord (placeCompletion K (.inl v))).map_inv, hx', ht₀,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel]
      rfl
    have hopen : IsOpen {w : (placeCompletion K (.inl v)) | w - u ∈ FML.lattice (placeCompletion K (.inl v)) (e : ℤ)} :=
      (isOpen_lattice (F := (placeCompletion K (.inl v))) (e : ℤ)).preimage (continuous_sub_right u)
    have hne : ({w : (placeCompletion K (.inl v)) | w - u ∈ FML.lattice (placeCompletion K (.inl v)) (e : ℤ)} : Set (placeCompletion K (.inl v))).Nonempty :=
      ⟨u, show u - u ∈ FML.lattice (placeCompletion K (.inl v)) (e : ℤ) by rw [sub_self]; exact zero_mem _⟩
    obtain ⟨z, hz⟩ := (denseRange_algebraMap v).exists_mem_open hopen hne
    have hz' : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) z - u) := hz
    have hz0 : FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) z) = 0 := by
      have hu' : u ∈ ordShell (0 : ℤ) := hu
      have h := ord_add_eq_of_lt hu' (le_trans (WithTop.coe_le_coe.mpr (by omega)) hz')
      rwa [add_sub_cancel] at h
    have hzv : v.valuation K z = 1 := (valuation_eq_one_iff_ord' v).mpr hz0
    obtain ⟨b, hb⟩ := exists_integer_near v (le_of_eq hzv) e
    let d : R[S] := algebraMap (𝓞 K) R[S] b
    have hdK : (d : K) = algebraMap (𝓞 K) K b := rfl
    have hdv : v.valuation K (d : K) = 1 := by
      rw [← hzv, hdK]
      refine (v.valuation K).map_eq_of_sub_lt ?_
      rw [hzv]
      exact hb.trans_lt (exp_neg_lt_one he)
    have hunit : IsUnit (Ideal.Quotient.mk (valIdeal S v hv e) d) := (isUnit_mk_iff he d).mpr hdv
    let y : Y := ⟨_, hunit⟩
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    have h1 : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
        (algebraMap K (placeCompletion K (.inl v)) ((KPRankTwoGaussFactor.residueLift y.1 : K) - (d : K))) :=
      le_ord_algebraMap_sub_of_mk_eq hv (mk_residueLift _)
    have h2 : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) ((d : K) - z)) :=
      (valuation_le_iff_ord' v (e : ℤ)).mp (by rw [hdK]; exact hb)
    have hsum : u - algebraMap K (placeCompletion K (.inl v)) (KPRankTwoGaussFactor.residueLift y.1 : K) =
        -((algebraMap K (placeCompletion K (.inl v)) z - u) + algebraMap K (placeCompletion K (.inl v)) ((d : K) - z) +
          algebraMap K (placeCompletion K (.inl v)) ((KPRankTwoGaussFactor.residueLift y.1 : K) - (d : K))) := by
      rw [map_sub, map_sub]
      ring
    have h3 : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) (u - algebraMap K (placeCompletion K (.inl v)) (KPRankTwoGaussFactor.residueLift y.1 : K)) := by
      rw [hsum, FML.ord_neg]
      exact (FML.ord (placeCompletion K (.inl v))).map_le_add ((FML.ord (placeCompletion K (.inl v))).map_le_add hz' h2) h1
    change x + -rep y ∈ FML.lattice (placeCompletion K (.inl v)) (k + e)
    have hxeq : x + -rep y = algebraMap K (placeCompletion K (.inl v)) t₀ * (u - algebraMap K (placeCompletion K (.inl v)) (KPRankTwoGaussFactor.residueLift y.1 : K)) := by
      change x + -algebraMap K (placeCompletion K (.inl v)) (t₀ * (KPRankTwoGaussFactor.residueLift y.1 : K)) = _
      rw [hudef, map_mul, mul_sub, mul_div_cancel₀ _ ht₀P]
      ring
    rw [hxeq]
    change ((k + e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) _
    rw [FML.ord_mul, ht₀]
    calc ((k + e : ℤ) : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) + ((e : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_add]
      _ ≤ _ := add_le_add_right h3 _
  have hunion : ordShell k = ⋃ y, cell y :=
    le_antisymm hcover (Set.iUnion_subset hsub)
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro y y' hyy'
    refine Set.disjoint_left.mpr fun x hx hx' => hyy' ?_
    have h := sub_mem (hcell_mem y' x hx') (hcell_mem y x hx)
    have heq : x - rep y' - (x - rep y) =
        algebraMap K (placeCompletion K (.inl v)) t₀ * algebraMap K (placeCompletion K (.inl v)) ((KPRankTwoGaussFactor.residueLift y.1 : K) - (KPRankTwoGaussFactor.residueLift y'.1 : K)) := by
      change x - algebraMap K (placeCompletion K (.inl v)) (t₀ * _) - (x - algebraMap K (placeCompletion K (.inl v)) (t₀ * _)) = _
      rw [map_mul, map_mul, map_sub]
      ring
    rw [heq] at h
    have h' : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
        (algebraMap K (placeCompletion K (.inl v)) ((KPRankTwoGaussFactor.residueLift y.1 : K) - (KPRankTwoGaussFactor.residueLift y'.1 : K))) := by
      have h2 : ((k + e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) _ := h
      rw [FML.ord_mul, ht₀] at h2
      generalize FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) ((KPRankTwoGaussFactor.residueLift y.1 : K) - (KPRankTwoGaussFactor.residueLift y'.1 : K))) = o
        at h2 ⊢
      induction o using WithTop.recTopCoe with
      | top => exact le_top
      | coe m =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at h2
        exact WithTop.coe_le_coe.mpr (by omega)
    have hmk := mk_eq_of_le_ord_algebraMap_sub hv h'
    rw [mk_residueLift, mk_residueLift] at hmk
    exact Subtype.ext hmk
  have hmeas : ∀ y : Y, MeasurableSet (cell y) := fun y =>
    (isClosed_lattice (k + e)).measurableSet.preimage (measurable_id.add_const _)
  have hvol : ∀ y : Y, μ (cell y) = μ (FML.lattice (placeCompletion K (.inl v)) (k + e) : Set (placeCompletion K (.inl v))) := fun y =>
    measure_preimage_add_right μ _ _
  have hL : μ (FML.lattice (placeCompletion K (.inl v)) (k + e) : Set (placeCompletion K (.inl v))) ≠ ⊤ :=
    (isCompact_lattice (k + e)).measure_lt_top.ne
  have hconst : ∀ y : Y, ∀ x ∈ cell y, f x = f (rep y) := by
    intro y x hx
    have h := hf (rep y) (hrep y) (x - rep y) (hcell_mem y x hx)
    rwa [add_sub_cancel] at h
  rw [hunion, integral_iUnion_fintype hmeas hdisj fun y =>
    (integrableOn_const (by rw [hvol]; exact hL)).congr_fun (fun x hx => (hconst y x hx).symm)
      (hmeas y)]
  unfold unitSum
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [setIntegral_congr_fun (hmeas y) (hconst y), setIntegral_const, Complex.real_smul]
  simp only [Measure.real, hvol]
  rfl

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
