import Langlands.Covering.KazhdanPatterson.KPUniformTorsionGerm

/-! # Power transfer on the locus admitting polynomial roots -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set Filter _root_.Topology HarmonicAnalysis UnitConjugation Module
open NormalizedTwoCocycle.Extension (projection)
open BaseChange (unitConjugationAlgEquiv)
open _root_.Algebra _root_.Polynomial
open private cover_condition match_zero_power from
  Langlands.Covering.KazhdanPatterson.KPCoverPowerTransfer

attribute [local instance] trivialCoefficientAction

variable {F R A : Type} [Field F] [Ring R] [Algebra F R] {n : ℕ} {ζ : F}
local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

/-- A polynomial root makes the extra centralizer equations into commutation
with a family of orthogonal idempotents. -/
theorem kpPolynomialCentralizer_induction (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0)
    (s : Rˣ) (hr : (kpPolynomialRoots F n (s.val ^ n)).Nonempty) (P : Subalgebra F R → Prop)
    (base : P (C(F, s.val ^ n)))
    (step : ∀ (T : Subalgebra F R) (a : T), IsIdempotentElem a → P T →
      P (kpCentralizerStep T a)) : P (C(F, s.val)) := by
  obtain ⟨z,hz,he⟩ := hr
  have hn' : n ≠ 0 := fun h => hn (by rw [h,Nat.cast_zero])
  have hu : IsUnit z := (isUnit_pow_iff hn').mp (he.symm ▸ s.isUnit.pow n)
  obtain ⟨w,rfl⟩ := hu
  let t := s.val * (↑w⁻¹ : R)
  have hw {b : R} (hb : Commute b (s.val ^ n)) : Commute b w.val :=
    commute_of_mem_adjoin_singleton_of_commute hz hb
  have ht : t ^ n = 1 := by
    unfold t
    rw [(hw ((Commute.refl _).pow_right _)).units_inv_right.mul_pow, ← he,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]
  let S := C(F, s.val ^ n)
  let e (i : Fin n) := kpCyclicProjector ζ t i
  obtain ⟨_,hi,ho,hc⟩ := kpCyclicProjector_spec hζ hn ht
  have hiff (b : R) : Commute b s.val ↔ Commute b (s.val ^ n) ∧ ∀ i, Commute b (e i) := by
    rw [← hc]
    constructor
    · intro h
      exact ⟨h.pow_right _, h.mul_right (hw (h.pow_right _)).units_inv_right⟩
    · rintro ⟨hb,h⟩
      simpa [t,mul_assoc] using h.mul_right (hw hb)
  have hm (i) : e i ∈ S := mem_centralizer_singleton_iff.mpr
    ((((hiff _).mp (Commute.refl _)).2 i).pow_left n).eq
  have hcomm (i j) : Commute (e i) (e j) := by
    by_cases hij : i = j
    · subst j; exact Commute.refl _
    exact (ho i j hij).trans (ho j i (Ne.symm hij)).symm
  have eq : C(F, s.val) = S ⊓ Subalgebra.centralizer F (range e) := by
    ext b
    change b ∈ C(F, s.val) ↔ b ∈ S ∧ b ∈ Subalgebra.centralizer F (range e)
    unfold S
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
      Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    simpa only [Commute, SemiconjBy, eq_comm] using hiff b
  rw [eq]
  exact kpJointCentralizer_induction S e hm hi hcomm P base step

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [FiniteDimensional F R] [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R]
    [Nontrivial R] [IsSemisimpleRing R] [MeasurableSpace Rˣ] [BorelSpace Rˣ]
    [CommGroup A] {τ : CentralTwoCocycle Rˣ A}

set_option maxHeartbeats 1000000 in
/-- Uniform transfer at a semisimple element admitting a polynomial root
of its power and a regular-power limit of the lift. -/
theorem kpPolynomialPowerGerm (D : LocalSplitData (projection τ))
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (s : Rˣ) (hs : (_root_.Algebra.lmul F R s.val).IsSemisimple)
    (hr : (kpPolynomialRoots F n (s.val ^ n)).Nonempty) :
    letI := D.topology
    ∀ (μ : Measure Rˣ) [μ.IsHaarMeasure] (p : Rˣ → τ.Extension),
    (∀ z, projection τ (p z) = z ^ n) →
    (∃ y, projection τ y = s ^ n ∧ Tendsto p (𝓝[{z : Rˣ | z.val ^ n ∈ regularSet F R}] s) (𝓝 y)) →
    ∃ T : SchwartzBruhat τ.Extension → SchwartzBruhat R,
      ∀ᶠ x in 𝓝 s.val, ∀ φ, KPCoverPowerMatch F (D := D) n p μ φ x (T φ) := by
  let := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space R := t2Space_of_finiteDimensional F R
  intro μ _ p hπ hp
  obtain ⟨y,hy,ht⟩ := hp
  have hn' : n ≠ 0 := by exact_mod_cast hn
  have : IsSemisimpleRing (C(F, s.val ^ n)) := by
    apply isSemisimpleRing_centralizer_of_isSemisimple
    rw [map_pow]
    exact hs.pow n
  have hd := kpPolynomialCentralizer_induction hζ hn s hr (KPEmbeddedDescent _)
    (KPEmbeddedDescent.refl _) (fun _ a ha h => h.step a ha)
  obtain ⟨L,hL⟩ := kpInvariantSection_one F τ D hn hA
  obtain ⟨q,hq⟩ := kpInversePolynomialRoot (F := F) (t := s ^ n) hn'
    (by rw [Units.val_pow_eq_pow_val]; exact hr)
  let S := L.powerTranslate q hn' hA
  have hy' : (projection τ y : R) ∈ S.domain := by
    rw [hy]
    change aeval (s ^ n : Rˣ).val q ^ n * (s ^ n : Rˣ).val ∈ L.domain
    rwa [hq]
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  obtain ⟨G,hg⟩ := S.uniform_test hv y hy'
  obtain ⟨T,hf⟩ := kpUniformPowerGerm_of_descent hn' s hs hd μ
  refine ⟨T ∘ G, ?_⟩
  have ha := eventually_nhdsWithin_iff.mp (ht.eventually hg)
  filter_upwards [hv.isOpenMap.image_mem_nhds (show _ ∈ 𝓝 s from ha), hf] with x hx hmatch
  obtain ⟨w,hw,rfl⟩ := hx
  intro φ z hz _ hreg
  obtain rfl : z = w := Units.ext hz
  refine ⟨G φ, ?_, (hmatch (G φ) hreg).2⟩
  have h := hw hreg φ
  rwa [hπ, Units.val_pow_eq_pow_val] at h

/-- Global matching needs the local hypotheses only at semisimple roots whose
powers belong to the closure of the conjugates of the projected support. -/
def KPPolynomialDomainTransferStatement : Prop :=
  ∀ {F R A : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Ring R] [Algebra F R] [FiniteDimensional F R]
    [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R] [Nontrivial R]
    [IsSemisimpleRing R] [MeasurableSpace Rˣ] [BorelSpace Rˣ] [CommGroup A]
    {τ : CentralTwoCocycle Rˣ A} (D : LocalSplitData (projection τ))
    {n : ℕ} {ζ : F}, IsPrimitiveRoot ζ n → (n : F) ≠ 0 →
    (∀ a : A, a ^ n = 1) → letI := D.topology
    ∀ (μ : Measure Rˣ) [μ.IsHaarMeasure] (p : Rˣ → τ.Extension),
    (∀ z, projection τ (p z) = z ^ n) →
    (∀ (u : τ.Extension) (z : Rˣ),
      p (projection τ u * z * (projection τ u)⁻¹) = u * p z * u⁻¹) →
    ∀ φ : SchwartzBruhat τ.Extension,
    (∀ s : Rˣ, (_root_.Algebra.lmul F R s.val).IsSemisimple →
      s.val ^ n ∈ closure (conjugationSaturation ((Units.val ∘ projection τ) '' Function.support (φ : τ.Extension → ℂ))) →
      (kpPolynomialRoots F n (s.val ^ n)).Nonempty ∧
      ∃ y, projection τ y = s ^ n ∧ Tendsto p (𝓝[{z : Rˣ | z.val ^ n ∈ regularSet F R}] s) (𝓝 y)) →
    ∃ f : SchwartzBruhat R, Function.support (f : R → ℂ) ⊆ {x | IsUnit x} ∧
      ∀ x, KPCoverPowerMatch F (D := D) n p μ φ x f

set_option maxHeartbeats 1000000 in
theorem kpPolynomialDomainTransfer : KPPolynomialDomainTransferStatement := by
  intro F R A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D n ζ hζ hn hA
  let := D.topology
  intro μ _ p hπ hc φ hloc
  let W := (Units.val ∘ projection τ) '' Function.support (φ : τ.Extension → ℂ)
  let Z := closure (conjugationSaturation W)
  have hz (x : R) (hx : x ^ n ∉ Z) (f : SchwartzBruhat R)
      (hf : ∀ v, f (conjugationHomeomorph v x) = 0) :
      KPCoverPowerMatch F (D := D) n p μ φ x f := by
    intro z he hr hy
    refine ⟨0, fun u => ?_, (match_zero_power (μ := μ) hr hy).congr_root (fun v => (hf v).symm)⟩
    change 0 = φ _
    symm
    by_contra h
    apply hx
    apply subset_closure
    apply mem_conjugationSaturation_iff.mpr
    refine ⟨(projection τ u)⁻¹, _, ⟨_,h,rfl⟩, ?_⟩
    simp only [Function.comp_apply,map_mul,map_inv,hπ,Units.val_mul,Units.val_pow_eq_pow_val,he]
    simp [mul_assoc]
  let ω := (Units.val ∘ projection τ) '' tsupport (φ : τ.Extension → ℂ)
  have hω : IsCompact ω := φ.hasCompactSupport.isCompact.image
    (Units.continuous_val.comp D.continuous_projection)
  have hn' : n ≠ 0 := by exact_mod_cast hn
  obtain ⟨B⟩ := kpPowerDomain_nonempty F (Nat.pos_of_ne_zero hn') ω hω
    (by rintro _ ⟨a, _, rfl⟩; exact (projection τ a).isUnit)
  have hQ := cover_condition (F := F) (D := D) (n := n) (μ := μ) p hc φ
  have hpatch : ∀ s ∈ B.domain, (_root_.Algebra.lmul F R s).IsSemisimple →
      ∃ f, ∀ᶠ x in 𝓝 s, KPCoverPowerMatch F (D := D) n p μ φ x f := by
    intro s hs hS
    by_cases h : s ^ n ∈ Z
    · let t := (B.units s hs).unit
      obtain ⟨hr,hp⟩ := hloc t hS h
      obtain ⟨T,hT⟩ := kpPolynomialPowerGerm D hζ hn hA t hS hr μ p hπ hp
      exact ⟨T φ,hT.mono fun _ hx => hx φ⟩
    · refine ⟨0,?_⟩
      have ho : IsOpen Zᶜ := isClosed_closure.isOpen_compl
      filter_upwards [(continuous_id.pow n).continuousAt.preimage_mem_nhds (ho.mem_nhds h)] with x hx
      exact hz x hx _ (fun _ => rfl)
  obtain ⟨f,hf,hm⟩ := hQ.patch F B hpatch
  refine ⟨f, fun x hx => B.units x (hf hx), fun x => ?_⟩
  by_cases hb : x ∈ B.domain
  · exact hm x hb
  have hout (v : Rˣ) : conjugationHomeomorph v x ∉ B.domain := by
    intro hv
    apply hb
    simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] using
      B.stable v⁻¹ _ hv
  intro z hz' hx hy
  refine ⟨0, fun u => ?_, (match_zero_power (μ := μ) hx hy).congr_root ?_⟩
  · change 0 = φ _
    symm
    by_contra hu
    apply hout (projection τ u)
    apply B.contains
    refine ⟨_, subset_tsupport _ hu, ?_⟩
    simp only [Function.comp_apply, map_mul, map_inv, hπ, Units.val_mul, Units.val_pow_eq_pow_val, hz']
    exact map_pow (unitConjugationAlgEquiv (F := F) (projection τ u)) x n
  · intro v
    exact (show f (conjugationHomeomorph v x) = 0 from
      by_contra fun hne => hout v (hf hne)).symm

end Langlands.KazhdanPatterson
