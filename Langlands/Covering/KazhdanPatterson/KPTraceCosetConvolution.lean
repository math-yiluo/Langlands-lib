import Langlands.Covering.KazhdanPatterson.KPTraceLocalInsertion
import Langlands.Covering.KazhdanPatterson.SphericalConvolution
import Langlands.Representation.Hecke.DoubleCoset

/-! # Integrating compact double cosets on spherical functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Set Hecke Hecke.TestFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

/-- A normalized double coset integrates a finite sum when the indexing map
has exactly the left cosets of `K` as fibres on that double coset. -/
theorem kpTraceDoubleCoset_sum {Q : Type*} (g : G) (p : G → Q)
    (hp : ∀ x ∈ doubleCosetSet K g, ∀ y ∈ doubleCosetSet K g, p x = p y ↔ x⁻¹ * y ∈ K)
    (f : Q → ℂ) (hf : Function.support f ⊆ p '' doubleCosetSet K g) :
    (∫ x, HeckeAlgebra.Corner.doubleCoset K hK μ g x * f (p x) ∂μ) = ∑ᶠ q, f q := by
  classical
  let D := doubleCosetSet K g
  let π : G → G ⧸ K.toSubgroup := QuotientGroup.mk
  let : DiscreteTopology (G ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  have hfin : (p '' D).Finite := by
    have hπ : (π '' D).Finite := ((isCompact_doubleCosetSet K hK g).image
      QuotientGroup.continuous_mk).finite_of_discrete
    apply (hπ.image (fun q => p q.out)).subset
    rintro _ ⟨x, hx, rfl⟩
    have he : π x = π (π x).out := (QuotientGroup.out_eq' (π x)).symm
    have hk : x⁻¹ * (π x).out ∈ K := QuotientGroup.eq.mp he
    have ho : (π x).out ∈ D := by
      simpa only [mul_inv_cancel_left] using (mul_mem_doubleCosetSet_right K g ⟨_, hk⟩ x).2 hx
    exact ⟨π x, ⟨x, hx, rfl⟩, ((hp x hx _ ho).2 hk).symm⟩
  let S := hfin.toFinset
  have hs (q : Q) : q ∈ S ↔ q ∈ p '' D := hfin.mem_toFinset
  let E (q : Q) := {x | x ∈ D ∧ p x = q}
  have hE (q : Q) (hq : q ∈ S) : MeasurableSet (E q) ∧ μ (E q) = μ (K : Set G) := by
    obtain ⟨x, hx, rfl⟩ := (hs q).mp hq
    have he : E (p x) = (fun y => x⁻¹ * y) ⁻¹' (K : Set G) := by
      ext y
      change y ∈ D ∧ p y = p x ↔ x⁻¹ * y ∈ K
      refine ⟨fun h => (hp x hx y h.1).1 h.2.symm, fun h => ?_⟩
      have hy : y ∈ D := by simpa only [mul_inv_cancel_left] using (mul_mem_doubleCosetSet_right K g ⟨_, h⟩ x).2 hx
      exact ⟨hy, ((hp x hx y hy).2 h).symm⟩
    rw [he]
    exact ⟨K.isOpen.measurableSet.preimage (continuous_const.mul continuous_id).measurable,
      measure_preimage_mul μ _ _⟩
  let a := (μ.real (K : Set G) : ℂ)⁻¹
  let H (q : Q) := (E q).indicator (fun _ => a * f q)
  have hi (q : Q) (hq : q ∈ S) : Integrable (H q) μ := by
    unfold H
    rw [integrable_indicator_iff (hE q hq).1]
    exact integrableOn_const (by rw [(hE q hq).2]; exact hK.measure_lt_top.ne)
  have he (x : G) : HeckeAlgebra.Corner.doubleCoset K hK μ g x * f (p x) =
      ∑ q ∈ S, H q x := by
    rw [HeckeAlgebra.Corner.doubleCoset_apply]
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, mul_one, Finset.sum_eq_single_of_mem (p x) ((hs _).2 ⟨x,hx,rfl⟩)]
      · exact (indicator_of_mem (s := E (p x)) ⟨hx, rfl⟩ (fun _ => a * f (p x))).symm
      · exact fun q _ h => indicator_of_notMem (fun t : x ∈ E q => h t.2.symm) _
    · rw [indicator_of_notMem hx, mul_zero, zero_mul]
      exact (Finset.sum_eq_zero fun q _ => indicator_of_notMem (fun t : x ∈ E q => hx t.1) _).symm
  simp_rw [he]
  rw [integral_finsetSum _ hi, finsum_eq_sum_of_support_subset _ (s := S)
    (fun q hq => (hs q).2 (hf hq))]
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold H a
  rw [integral_indicator_const _ (hE q hq).1, Complex.real_smul,
    show μ.real (E q) = μ.real (K : Set G) by simp only [Measure.real, (hE q hq).2],
    mul_inv_cancel_left₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK)]

variable {Y C A : Type*} [Group Y] [Group C] [Group A]
  {L : Subgroup Y} {ζ : C →* Y} {χ : C →* ℂˣ} {d : Y →* A}

/-- A degree map trivial on the level detects central elements modulo the
level once their character value is fixed. -/
def kpTraceCentralKernel (L : Subgroup Y) (ζ : C →* Y) (χ : C →* ℂˣ) (d : Y →* A) : Prop :=
  (∀ k ∈ L, d k = 1) ∧ ∀ c, d (ζ c) = 1 → χ c = 1 → ζ c ∈ L

local notation "Q" => Y ⧸ (L ⊔ ζ.range)

theorem kpTraceCentralKernel.separate (h : kpTraceCentralKernel L ζ χ d)
    (hz : ∀ c y, Commute (ζ c) y) {φ : Y → ℂ} (hφ : IsSphericalHeckeFunction L ζ χ φ)
    {x y : Y} (hd : d x = d y) (he : φ x = φ y) (hne : φ x ≠ 0)
    (hq : (QuotientGroup.mk x : Q) = QuotientGroup.mk y) : x⁻¹ * y ∈ L := by
  let : ζ.range.Normal := Subgroup.normal_of_le_center (by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun g => (hz z g).symm.eq)
  obtain ⟨k, hk, _, ⟨c, rfl⟩, hc⟩ := Subgroup.mem_sup_of_normal_right.mp
    (QuotientGroup.eq.mp hq)
  have hdc := congrArg d hc
  rw [map_mul, h.1 k hk, one_mul, map_mul, map_inv, hd, inv_mul_cancel] at hdc
  have hy : y = ζ c * (x * k) := by
    rw [(hz c (x * k)).eq, mul_assoc, hc, mul_inv_cancel_left]
  rw [hy, hφ.2.1, hφ.right_mul _ hk] at he
  have hi : (χ c)⁻¹ = 1 := Units.ext (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm))
  rw [← hc]
  exact L.mul_mem hk (h.2 _ hdc (inv_eq_one.mp hi))

/-- Integration of a scaled compact double coset against a spherical factor
realizes central convolution. The coordinate change need only preserve the level. -/
theorem kpTraceInsert.doubleCoset (e : G ≃* Y) (hL : ∀ x, e x ∈ L ↔ x ∈ K)
    (hz : ∀ c y, Commute (ζ c) y) (hd : kpTraceCentralKernel L ζ χ d)
    (g : G) {a : ℂ} (ha : a ≠ 0) {φ ψ : Y → ℂ}
    (hφ : IsSphericalCosetFunction L ζ χ (e g) a φ) (hψ : IsSphericalHeckeFunction L ζ χ ψ) :
    kpTraceInsert μ e (fun x => a * HeckeAlgebra.Corner.doubleCoset K hK μ g x) ψ =
      sphericalConvolution L ζ φ ψ := by
  classical
  have hφ' := hφ.isSphericalHeckeFunction L χ hz
  have hv (x : G) (hx : x ∈ doubleCosetSet K g) : d (e x) = d (e g) ∧ φ (e x) = a := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_doubleCosetSet K g x).1 hx
    have hu' := (hL u).2 hu
    have hv' := (hL v).2 hv
    rw [map_mul e, map_mul e, hφ'.1 _ hu' _ hv', sphericalCosetFunction_self L χ hφ,
      map_mul, map_mul, hd.1 _ hu', hd.1 _ hv', one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  let p : G → Q := fun x => QuotientGroup.mk (e x)
  have hp (x : G) (hx : x ∈ doubleCosetSet K g) (y : G) (hy : y ∈ doubleCosetSet K g) :
      p x = p y ↔ x⁻¹ * y ∈ K := by
    rw [← hL, map_mul, map_inv]
    exact ⟨hd.separate hz hφ' ((hv _ hx).1.trans (hv _ hy).1.symm)
      ((hv _ hx).2.trans (hv _ hy).2.symm) ((hv _ hx).2.symm ▸ ha),
      fun h => QuotientGroup.eq.mpr ((le_sup_left : L ≤ L ⊔ ζ.range) h)⟩
  funext y
  let f : Q → ℂ := fun q => φ q.out * ψ (q.out⁻¹ * y)
  have hf : Function.support f ⊆ p '' doubleCosetSet K g := by
    intro q hq
    have hn : φ q.out ≠ 0 := left_ne_zero_of_mul hq
    obtain ⟨u, hu, v, hv, c, he⟩ := not_not.mp (mt (hφ.2 q.out) hn)
    refine ⟨e.symm u * g, (mem_doubleCosetSet K g _).2
      ⟨e.symm u, (hL _).1 (by simpa using hu), 1, K.one_mem, (mul_one _).symm⟩, ?_⟩
    unfold p
    rw [map_mul, e.apply_symm_apply, ← QuotientGroup.out_eq' q, he, mul_assoc (u * e g)]
    exact (QuotientGroup.mk_mul_of_mem _ ((L ⊔ ζ.range).mul_mem
      ((le_sup_right : ζ.range ≤ L ⊔ ζ.range) ⟨c, rfl⟩)
      ((le_sup_left : L ≤ L ⊔ ζ.range) hv))).symm
  change (∫ x, a * HeckeAlgebra.Corner.doubleCoset K hK μ g x * ψ ((e x)⁻¹ * y) ∂μ) =
    ∑ᶠ q, f q
  rw [← kpTraceDoubleCoset_sum K hK μ g p hp f hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ doubleCosetSet K g
  · have hs : f (p x) = a * ψ ((e x)⁻¹ * y) := by
      have ht := sphericalSummand_eq_of_mk_eq L hz hφ' (hψ.inv_isRightSpherical L hz)
        y⁻¹ (x := (p x).out) (y := e x) (QuotientGroup.out_eq' (p x))
      simpa only [f, mul_inv_rev, inv_inv, (hv _ hx).2] using ht
    rw [hs, mul_assoc, mul_left_comm]
  · rw [HeckeAlgebra.Corner.doubleCoset_apply, indicator_of_notMem hx]
    simp

end Langlands.KazhdanPatterson
