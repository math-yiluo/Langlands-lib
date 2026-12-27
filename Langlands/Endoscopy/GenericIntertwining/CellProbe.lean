import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof
import Langlands.Endoscopy.GenericIntertwining.SingleJacquet

/-! # A normalized flat test on the open Jacquet cell -/

noncomputable section
open Filter Topology MeasureTheory Pointwise

namespace Langlands.Endoscopy.GenericIntertwining

open OpenCell
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {U K : Subgroup G}
    {D P : Parabolic G} {π : ℂ → Representation ℂ D.M V}
    {c : JacquetCell U} {χ : U →* ℂˣ} {ω : Module.Dual ℂ V}
    {Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))} {S B : Set ℂ}

namespace JacquetCell

/-- A compact open piece of the cell in the compact picture, small enough
that the Whittaker character is trivial there. -/
structure Window (c : JacquetCell U) (χ : U →* ℂˣ) (D : Parabolic G) (K : Subgroup G) where
  closed : IsClosed (D.P : Set G)
  chart : IsOpenEmbedding (cellMap D.P c.domain c.long)
  carrier : Set c.domain
  compact : IsCompact carrier
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  inside : ∀ n ∈ carrier, c.long⁻¹ * (n : G) ∈ K
  trivialOn : ∀ n ∈ carrier, χ (Subgroup.inclusion c.le n) = 1

namespace Window

/-- Intersect the compact model with the kernel on the integration domain. -/
def ofCompact (h : c.Continues χ D K π ω Ω S B) (hP : IsClosed (D.P : Set G))
    (hc : IsClosed (c.domain : Set G)) (he : IsOpenEmbedding (cellMap D.P c.domain c.long))
    (hl : c.long ∈ K) (hχ : IsOpen ((χ.comp (Subgroup.inclusion c.le)).ker : Set c.domain)) :
    Window c χ D K := by
  let W := K.subgroupOf c.domain ⊓ (χ.comp (Subgroup.inclusion c.le)).ker
  have ho : IsOpen (W : Set c.domain) := (h.isOpen.preimage continuous_subtype_val).inter hχ
  refine ⟨hP, he, W, ?_, ho, ⟨1, W.one_mem⟩,
    fun n hn => K.mul_mem (K.inv_mem hl) hn.1, fun n hn => hn.2⟩
  exact (hc.isClosedEmbedding_subtypeVal.isCompact_preimage h.compact).of_isClosed_subset
    (⟨W, ho⟩ : OpenSubgroup c.domain).isClosed (fun n hn => hn.1)

variable (W : Window c χ D K)

omit [LocallyCompactSpace G] [BorelSpace G] in
theorem closed_image :
    IsClosed (cellMap D.P c.domain c.long '' (Set.univ ×ˢ W.carrier)) := by
  have e : cellMap D.P c.domain c.long '' (Set.univ ×ˢ W.carrier) =
      (D.P : Set G) * ((fun n : c.domain => c.long⁻¹ * (n : G)) '' W.carrier) := by
    ext x
    constructor
    · rintro ⟨⟨p,n⟩, ⟨-,hn⟩, rfl⟩
      exact ⟨p, p.2, _, ⟨n, hn, rfl⟩, by simp [cellMap, mul_assoc]⟩
    · rintro ⟨p,hp,_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨(⟨p,hp⟩, n), ⟨trivial, hn⟩, by simp [cellMap, mul_assoc]⟩
  rw [e]
  exact W.closed.mul_right_of_isCompact
    (W.compact.image (continuous_const.mul continuous_subtype_val))

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [BorelSpace G] in
theorem volume_ne_zero : (c.μ.real W.carrier : ℂ) ≠ 0 := by
  have := c.haar
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨W.isOpen.measure_ne_zero c.μ W.nonempty, W.compact.measure_lt_top.ne⟩)

/-- The explicit function on the whole group, including the zero extension.
The half modulus is included in the parabolic action. -/
def value (σ : Representation ℂ D.M V) (v : V) : G → V :=
  cellFun D.P c.domain c.long (twist D.half.toMonoidHom (σ.comp D.split.projection))
    v W.carrier

omit [BorelSpace G] in
open Classical in
theorem value_cell (σ : Representation ℂ D.M V) (v : V) (n : c.domain) :
    W.value σ v (c.long⁻¹ * n) = if n ∈ W.carrier then v else 0 := by
  have e := cellFun_cellMap (σ := twist D.half.toMonoidHom (σ.comp D.split.projection))
    (v := v) (N₀ := W.carrier) W.chart.injective 1 n
  simp only [cellMap, OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at e
  exact e

omit [BorelSpace G] in
theorem exists_flat (h : c.Continues χ D K π ω Ω S B)
    (hs : IsSmooth ((π 0).comp D.split.projection)) (v : V) :
    ∃ f : ∀ z, D.sections (π z), Flat D K π f ∧
      ∀ z g, D.eval (π z) (f z) g = W.value (π z) v g := by
  classical
  let σ := twist D.half.toMonoidHom ((π 0).comp D.split.projection)
  have hfix : ∃ H : OpenSubgroup D.P, ∀ p : H, σ p v = v := by
    obtain ⟨H, hH⟩ := hs v
    let H' : OpenSubgroup D.P := ⟨D.half.toMonoidHom.ker, D.half.isOpen_ker⟩
    refine ⟨H ⊓ H', fun p => ?_⟩
    have hp : ((π 0).comp D.split.projection) p v = v :=
      (Representation.mem_invariants _ _).mp hH ⟨p, p.2.1⟩
    have he : D.half.toMonoidHom p = 1 := p.2.2
    change ((D.half.toMonoidHom p : ℂˣ) : ℂ) • ((π 0).comp D.split.projection) p v = v
    rw [he, hp, Units.val_one, one_smul]
  obtain ⟨O, hO⟩ := exists_uniform σ (F := W.value (π 0) v)
    (cellFun_mul W.chart.injective) h.compact h.iwasawa
    (cellFun_locally_constant W.chart W.closed_image W.isOpen hfix)
  let f₀ : D.sections (π 0) := Induction.smoothFunctionOf D.P σ (W.value (π 0) v)
    (cellFun_mul W.chart.injective) O hO
  obtain ⟨f, hf, he⟩ := h.lifts f₀
  refine ⟨f, hf, fun z g => ?_⟩
  have e₀ (x : G) : D.eval (π 0) (f 0) x = W.value (π 0) v x := by rw [he]; rfl
  by_cases hg : g ∈ cellMap D.P c.domain c.long '' (Set.univ ×ˢ W.carrier)
  · obtain ⟨⟨p,n⟩,⟨-,hn⟩,rfl⟩ := hg
    change D.eval _ _ ((p : G) * c.long⁻¹ * (n : G)) = W.value _ _ ((p : G) * c.long⁻¹ * (n : G))
    rw [mul_assoc, eval_mul, hf z _ (W.inside n hn), e₀, W.value_cell, ite_eq_left hn]
    unfold value
    rw [cellFun_mul W.chart.injective]
    exact congrArg _ ((W.value_cell (π z) v n).trans (ite_eq_left hn)).symm
  · exact (flat_eval_eq_zero hf h.iwasawa ((e₀ g).trans (cellFun_of_not_mem hg)) z).trans
      (cellFun_of_not_mem hg).symm

/-- Evaluation throughout the connected continuation domain. -/
theorem evaluate (h : c.Continues χ D K π ω Ω S B)
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) {v : V}
    (he : ∀ g, D.eval (π 0) (f 0) g = W.value (π 0) v g) :
    ∀ z ∈ S, (Ω z).val (f z) = (c.μ.real W.carrier : ℂ) * ω v := by
  have := c.haar
  obtain ⟨a, ha⟩ := h.nonempty
  apply (h.analytic f hf).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (c.μ.real W.carrier : ℂ) * ω v)) h.connected (h.region ha)
  filter_upwards [h.openRegion.mem_nhds ha] with z hz
  have e := hasIntegral hf h.iwasawa W.inside W.trivialOn v
    (fun n => (he _).trans (W.value_cell _ _ n)) W.isOpen.measurableSet
    W.compact.measure_lt_top.ne ω z
  exact (h.integral z hz (f z)).2.symm.trans (e.2.trans Complex.real_smul)

/-- Scale out both the Haar volume and the inducing functional. -/
def normalize (ω : Module.Dual ℂ V) (v : V) : V :=
  ((c.μ.real W.carrier : ℂ) * ω v)⁻¹ • v

variable (h : c.Continues χ D K π ω Ω S B) (hs : IsSmooth ((π 0).comp D.split.projection))

/-- Flat test whose value can be evaluated before applying the Weyl integral. -/
def test (v : V) (z : ℂ) : D.sections (π z) :=
  (W.exists_flat h hs (W.normalize ω v)).choose z

omit [BorelSpace G] in
theorem test_flat (v : V) : Flat D K π (W.test h hs v) :=
  (W.exists_flat h hs (W.normalize ω v)).choose_spec.1

omit [BorelSpace G] in
theorem test_eval (v : V) (z : ℂ) (g : G) :
    D.eval (π z) (W.test h hs v z) g = W.value (π z) (W.normalize ω v) g :=
  (W.exists_flat h hs (W.normalize ω v)).choose_spec.2 z g

theorem test_one {v : V} (hv : ω v ≠ 0) {z : ℂ} (hz : z ∈ S) :
    (Ω z).val (W.test h hs v z) = 1 := by
  rw [W.evaluate h (W.test_flat h hs v) (W.test_eval h hs v 0) z hz,
    normalize, map_smul, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero W.volume_ne_zero hv)]

end Window
end JacquetCell

namespace Lift.JacquetLine

variable {w : Lift D P} (y : w.JacquetLine K π)

/-- With the unit test the only comparison left is a scalar evaluation
of the target after the unnormalized integral. -/
def probeOfWindow (A : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z))))
    (C : ℂ → ℂ) (hd : Module.finrank ℂ (Whittaker.functionals y.U y.ρ (D.ind (π 0))) = 1)
    (W : y.left.Window y.ρ D K) (hs : IsSmooth ((π 0).comp D.split.projection))
    (v : V) (hv : y.ω v ≠ 0)
    (hc : ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s,
      C z * (y.Ωw z).val (A z (W.test y.source hs v z)) = 1) : y.Probe A C where
  dimension := hd
  f := W.test y.source hs v
  flat := W.test_flat y.source hs v
  nonzero := by rw [W.test_one y.source hs hv y.source.zero]; exact one_ne_zero
  compare := by
    obtain ⟨s, hs₀, he⟩ := hc
    refine ⟨s, hs₀, (he.and_eventually (mem_nhdsWithin_of_mem_nhds
      (y.source.openSet.mem_nhds hs₀))).mono ?_⟩
    intro z hz
    exact hz.1.trans (W.test_one y.source hs hv hz.2).symm

end Lift.JacquetLine

end Langlands.Endoscopy.GenericIntertwining
