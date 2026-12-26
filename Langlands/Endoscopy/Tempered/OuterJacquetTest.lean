import Langlands.Endoscopy.Tempered.OuterJacquetTestStatement
import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory GenericIntertwining Whittaker GenericIntertwining.OpenCell _root_.Topology
open scoped Classical Pointwise

universe g v

namespace JacquetTest
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U H : Subgroup G} {C : JacquetCell U} {χ : U →* ℂˣ} {P : Parabolic G}
    {τ : Representation ℂ P.M V} {ω : Module.Dual ℂ V}
    {Λ : functionals U χ (P.ind τ)}

/-- A continued functional on sections whose restriction to the integration cell
is a constant vector on a small set and vanishes elsewhere. -/
def Values (C : JacquetCell U) (χ : U →* ℂˣ) (P : Parabolic G)
    (τ : Representation ℂ P.M V) (ω : Module.Dual ℂ V) (Λ : functionals U χ (P.ind τ))
    (K : Subgroup G) : Prop :=
  ∀ (N : Set C.domain) (v : V) (f : P.sections τ), MeasurableSet N → C.μ N ≠ ⊤ →
    (∀ n ∈ N, C.long⁻¹ * (n : G) ∈ K) → (∀ n ∈ N, χ (Subgroup.inclusion C.le n) = 1) →
    (∀ n : C.domain, P.eval τ f (C.long⁻¹ * n) = if n ∈ N then v else 0) →
    Λ.val f = C.μ.real N • ω v

omit [BorelSpace G] in
theorem values_of_continuation (h : JacquetValue C χ P τ ω Λ) :
    ∃ K : Subgroup G, C.long ∈ K ∧ IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val) ∧ Values C χ P τ ω Λ K := by
  obtain ⟨K, π, Ω, S, A, hl, hc, rfl, hΩ⟩ := h
  obtain rfl := eq_of_heq hΩ
  refine ⟨K, hl, hc.isOpen, hc.compact, hc.iwasawa, ?_⟩
  intro N v f hm hf hK hχ heval
  obtain ⟨F, hF, rfl⟩ := hc.lifts f
  exact hc.eval_zero (b := fun _ => C.μ.real N • ω v) hF analyticOnNhd_const
    (fun z _ => hasIntegral hF hc.iwasawa hK hχ v heval hm hf ω z)

omit [BorelSpace G] in
private theorem values_zero {K : Subgroup G} (h : Values C χ P τ ω Λ K)
    (f : P.sections τ) (hf : ∀ n : C.domain, P.eval τ f (C.long⁻¹ * n) = 0) :
    Λ.val f = 0 := by
  simpa using h ∅ 0 f MeasurableSet.empty (by simp) (by simp) (by simp) (by simpa using hf)

omit [BorelSpace G] in
theorem testSection (K : Subgroup G) (hk : IsCompact (K : Set G))
    (hiw : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hp : IsClosed (P.P : Set G)) (hcell : IsOpenEmbedding (cellMap P.P C.domain C.long))
    (hl : C.long ∈ H) (hu : U ≤ H) (hs : IsSmooth (τ.comp P.split.projection))
    (N : Set C.domain) (ho : IsOpen N) (hc : IsCompact N) (v : V) :
    ∃ f : P.sections τ,
      (∀ n : C.domain, P.eval τ f (C.long⁻¹ * n) = if n ∈ N then v else 0) ∧
      (P.P ≤ H → ∀ y, y ∉ H → P.eval τ f y = 0) := by
  let σ := twist P.half.toMonoidHom (τ.comp P.split.projection)
  have hfix : ∃ J : OpenSubgroup P.P, ∀ p : J, σ p v = v := by
    obtain ⟨L, hL⟩ := hs v
    let L' : OpenSubgroup P.P := ⟨P.half.toMonoidHom.ker, P.half.isOpen_ker⟩
    refine ⟨L ⊓ L', fun p => ?_⟩
    have h₁ : (τ.comp P.split.projection) p v = v :=
      (Representation.mem_invariants _ _).mp hL ⟨p, p.2.1⟩
    have h₂ : P.half.toMonoidHom p = 1 := p.2.2
    change (P.half.toMonoidHom p : ℂ) • (τ.comp P.split.projection) p v = v
    rw [h₁, h₂, Units.val_one, one_smul]
  have hclosed : IsClosed (cellMap P.P C.domain C.long '' (Set.univ ×ˢ N)) := by
    have he : cellMap P.P C.domain C.long '' (Set.univ ×ˢ N) =
        (P.P : Set G) * ((fun n : C.domain => C.long⁻¹ * (n : G)) '' N) := by
      ext y
      constructor
      · rintro ⟨⟨p, n⟩, ⟨-, hn⟩, rfl⟩
        exact ⟨p, p.2, _, ⟨n, hn, rfl⟩, by simp [cellMap, mul_assoc]⟩
      · rintro ⟨a, ha, _, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨(⟨a, ha⟩, n), ⟨trivial, hn⟩, by simp [cellMap, mul_assoc]⟩
    rw [he]
    exact hp.mul_right_of_isCompact (hc.image (continuous_const.mul continuous_subtype_val))
  let F := cellFun P.P C.domain C.long σ v N
  obtain ⟨O, hO⟩ := exists_uniform σ (F := F) (cellFun_mul hcell.injective) hk hiw
    (cellFun_locally_constant hcell hclosed ho hfix)
  refine ⟨Induction.smoothFunctionOf P.P σ F (cellFun_mul hcell.injective) O hO, ?_, ?_⟩
  · intro n
    have hv := cellFun_cellMap (σ := σ) (v := v) (N₀ := N) hcell.injective 1 n
    simp only [cellMap, OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at hv
    exact hv
  · intro h y hy
    change F y = 0
    apply cellFun_of_not_mem
    rintro ⟨⟨p,n⟩, -, rfl⟩
    exact hy (H.mul_mem (H.mul_mem (h p.property) (H.inv_mem hl)) (hu (C.le n.property)))

/-- A continued Jacquet functional takes a nonzero value on a small
open cell section if the inducing functional is nonzero. -/
theorem nonzero (h : JacquetValue C χ P τ ω Λ) (hw : ω ≠ 0)
    (hs : IsSmooth (τ.comp P.split.projection)) (hp : IsClosed (P.P : Set G))
    (hd : IsClosed (C.domain : Set G)) (hc : IsOpenEmbedding (cellMap P.P C.domain C.long))
    (hk : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain)) :
    Λ ≠ 0 := by
  obtain ⟨K, hl, ho, hcompact, hiw, hv⟩ := values_of_continuation h
  obtain ⟨v, hn⟩ : ∃ v, ω v ≠ 0 := by
    by_contra! he
    exact hw (LinearMap.ext he)
  let N : Subgroup C.domain := K.subgroupOf C.domain ⊓ (χ.comp (Subgroup.inclusion C.le)).ker
  have hN : IsOpen (N : Set C.domain) := (ho.preimage continuous_subtype_val).inter hk
  have hcN : IsCompact (N : Set C.domain) := by
    have hcl : IsClosed (N : Set C.domain) := (⟨N, hN⟩ : OpenSubgroup C.domain).isClosed
    exact (hd.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact).of_isClosed_subset hcl
      fun _ h => h.1
  let := C.haar
  have hfin : C.μ (N : Set C.domain) ≠ ⊤ := hcN.measure_lt_top.ne
  have hpos : C.μ.real (N : Set C.domain) ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hN.measure_ne_zero C.μ ⟨1, N.one_mem⟩, hfin⟩
  obtain ⟨f, hf, _⟩ := testSection (H := ⊤) K hcompact hiw hp hc (Subgroup.mem_top _) le_top
    hs N hN hcN v
  have he := hv N v f hN.measurableSet hfin (fun n h => K.mul_mem (K.inv_mem hl) h.1)
    (fun n h => h.2) hf
  intro h0
  rw [h0] at he
  exact (smul_ne_zero hpos hn) he.symm

end JacquetTest
open JacquetTest

set_option maxHeartbeats 800000 in
theorem outerJacquetTest : OuterJacquetTestStatement.{g,v} := by
  intro G _ _ _ _ _ _ V _ _ U H C C' χ P Q ε q hu hε hl hχ hl' hq hm hp hd hc hk
    τ σ e ω Λ Λ' hs hω hw hΛ hΛ'
  obtain ⟨K, hlK, ho, hcompact, hiw, hv⟩ := values_of_continuation hΛ
  obtain ⟨K', hlK', ho', -, -, hv'⟩ := values_of_continuation hΛ'
  obtain ⟨v, hn⟩ : ∃ v, ω v ≠ 0 := by
    by_contra! h
    exact hω (LinearMap.ext h)
  let a : C.domain →* G := C'.domain.subtype.comp q.toMonoidHom
  let N : Subgroup C.domain := K.subgroupOf C.domain ⊓
    K'.comap a ⊓ (χ.comp (Subgroup.inclusion C.le)).ker
  have hN : IsOpen (N : Set C.domain) :=
    ((ho.preimage continuous_subtype_val).inter
      (ho'.preimage (continuous_subtype_val.comp q.continuous))).inter hk
  have hcN : IsCompact (N : Set C.domain) := by
    have hcl : IsClosed (N : Set C.domain) := (⟨N, hN⟩ : OpenSubgroup C.domain).isClosed
    exact (hd.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact).of_isClosed_subset hcl
      fun _ h => h.1.1
  have hmeas := hN.measurableSet
  have hfin : C.μ (N : Set C.domain) ≠ ⊤ := by
    let := C.haar
    exact hcN.measure_lt_top.ne
  have hpos : C.μ.real (N : Set C.domain) ≠ 0 := by
    let := C.haar
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hN.measure_ne_zero C.μ ⟨1, N.one_mem⟩, hfin⟩
  let N' : Set C'.domain := q.symm ⁻¹' (N : Set C.domain)
  have hmeas' : MeasurableSet N' := hmeas.preimage q.symm.continuous.measurable
  have hmem (n : C.domain) : q n ∈ N' ↔ n ∈ (N : Set C.domain) := by simp [N']
  have hvol : C'.μ N' = C.μ (N : Set C.domain) := by
    rw [← hm.map_eq, Measure.map_apply hm.measurable hmeas']
    exact congrArg C.μ (Set.ext hmem)
  have hchar (n : C.domain) :
      χ (Subgroup.inclusion C'.le (q n)) = χ (Subgroup.inclusion C.le n) := by
    obtain ⟨u, hu', hχ'⟩ := hχ (Subgroup.inclusion C.le n)
    have he : Subgroup.inclusion C'.le (q n) = u := by
      apply Subtype.ext
      exact (hq n).trans (eq_mul_inv_iff_mul_eq.mpr hu'.symm).symm
    rw [he, hχ']
  have heval (n : C.domain) :
      ε.rep⁻¹ * (C'.long⁻¹ * (q n : G)) = C.long⁻¹ * (n : G) * ε.rep⁻¹ := by
    rw [hl', hq]
    group
  have hcell : IsOpenEmbedding (cellMap P.P C.domain C.long) := hc
  obtain ⟨f, hf, hfH⟩ := testSection K hcompact hiw hp hcell hl hu hs N hN hcN v
  have h₁ : Λ.val (P.map e f) = C.μ.real (N : Set C.domain) • ω v := by
    have he : ω (e v) = ω v := LinearMap.congr_fun hw v
    rw [← he]
    refine hv N (e v) _ hmeas hfin (fun n h => K.mul_mem (K.inv_mem hlK) h.1.1)
      (fun n h => h.2) ?_
    intro n
    rw [Parabolic.map_eval, hf]
    split_ifs <;> simp
  have h₂ : Λ'.val (ε.left τ (P.ind τ ε.rep f)) = C'.μ.real N' • ω v := by
    refine hv' N' v _ hmeas' (hvol ▸ hfin) ?_ ?_ ?_
    · intro m hm'
      obtain ⟨n,rfl⟩ := q.surjective m
      exact K'.mul_mem (K'.inv_mem hlK') ((hmem n).mp hm').1.2
    · intro m hm'
      obtain ⟨n,rfl⟩ := q.surjective m
      rw [hchar]
      exact ((hmem n).mp hm').2
    · intro m
      obtain ⟨n,rfl⟩ := q.surjective m
      rw [Conjugator.left_eval, heval]
      change P.eval τ f (C.long⁻¹ * (n : G) * ε.rep⁻¹ * ε.rep) = _
      rw [inv_mul_cancel_right, hf, hmem]
  refine ⟨f, h₁.symm ▸ smul_ne_zero hpos hn, ?_, fun hinside => ⟨?_, ?_⟩⟩
  · rw [h₁, h₂, Measure.real, Measure.real, hvol]
  · apply values_zero hv
    intro n
    rw [Parabolic.map_eval]
    change e (P.eval τ f (C.long⁻¹ * (n : G) * ε.rep)) = 0
    have h : C.long⁻¹ * (n : G) ∈ H := H.mul_mem (H.inv_mem hl) (hu (C.le n.property))
    rw [hfH hinside _ (fun hx => hε ((H.mul_mem_cancel_left h).mp hx)), map_zero]
  · apply values_zero hv'
    intro m
    obtain ⟨n,rfl⟩ := q.surjective m
    rw [Conjugator.left_eval, heval]
    have h : C.long⁻¹ * (n : G) ∈ H := H.mul_mem (H.inv_mem hl) (hu (C.le n.property))
    exact hfH hinside _ (fun hx => hε (H.inv_mem_iff.mp ((H.mul_mem_cancel_left h).mp hx)))

end Langlands.Endoscopy.Tempered
