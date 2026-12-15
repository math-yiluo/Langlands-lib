import Langlands.Covering.KazhdanPatterson.KPUniformTorsionGerm

/-! # Power transfer for covering tests supported over a neighborhood of one -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set Filter _root_.Topology HarmonicAnalysis UnitConjugation Module
open NormalizedTwoCocycle.Extension (projection)
open BaseChange (unitConjugationAlgEquiv)
open private cover_condition match_zero_power from
  Langlands.Covering.KazhdanPatterson.KPCoverPowerTransfer

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 800000 in
/-- An open set containing all roots of one meets every orbit in a suitable
power domain over a neighborhood of one. -/
theorem kpSmallPowerDomain (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {R : Type*} [Ring R] [Algebra F R]
    [FiniteDimensional F R] [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R]
    [IsSemisimpleRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    {U : Set R} (hU : IsOpen U) (hu : ∀ s : R, s ^ n = 1 → s ∈ U) :
    ∃ (W : Set R) (_ : W ∈ 𝓝 (1 : R)) (D : KPPowerDomain n W),
      ∀ x ∈ D.domain, ∃ u : Rˣ, conjugationHomeomorph u x ∈ U := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  obtain ⟨K,hK,h1,hsub⟩ := exists_compact_subset hv.isOpen_range
    (show (1 : R) ∈ range (Units.val : Rˣ → R) from ⟨1,rfl⟩)
  obtain ⟨B⟩ := kpPowerDomain_nonempty F hn K hK (fun x hx => by
    obtain ⟨u,rfl⟩ := hsub hx
    exact u.isUnit)
  let C := fun x : R => leftRegularCoefficients F (x - 1)
  let P := fun x : R => C (x ^ n)
  have hC : Continuous C := continuous_leftRegularCoefficients.comp
    (continuous_id.sub continuous_const)
  have hP : Continuous P := hC.comp (continuous_id.pow n)
  have hconj (u : Rˣ) (x : R) : P (conjugationHomeomorph u x) = P x := by
    let i := unitConjugationAlgEquiv (F := F) u
    have he : (i x) ^ n - 1 = i (x ^ n - 1) := by rw [map_sub, map_pow, map_one]
    change leftRegularCoefficients F ((i x) ^ n - 1) = _
    rw [he]
    exact leftRegularCoefficients_conjugation u _
  let O := ⋃ u : Rˣ, (conjugationHomeomorph u) ⁻¹' U
  have ho : IsOpen O := isOpen_iUnion fun u => hU.preimage (conjugationHomeomorph u).continuous
  have hbad : IsCompact (P '' (B.reps ∩ Oᶜ)) :=
    (B.compact.inter_right ho.isClosed_compl).image hP
  have hzero : 0 ∉ P '' (B.reps ∩ Oᶜ) := by
    rintro ⟨x, ⟨_,hx⟩, he⟩
    obtain ⟨s,hs,hS⟩ := kpSemisimpleInClosure F x
    have hps : P s = 0 := closure_minimal (s := range fun u : Rˣ => conjugationHomeomorph u x)
      (t := {a | P a = 0}) (by
        rintro _ ⟨u,rfl⟩
        exact (hconj u x).trans he) (isClosed_eq hP continuous_const) hs
    have hnil := (leftRegularCoefficients_eq_zero_iff (F := F) (s ^ n - 1)).mp hps
    have hpow : s ^ n = 1 := by
      apply sub_eq_zero.mp
      apply _root_.Algebra.lmul_injective (R := F)
      rw [map_zero]
      apply End.eq_zero_of_isNilpotent_isSemisimple (hnil.map (_root_.Algebra.lmul F R))
      rw [map_sub, map_pow, map_one]
      exact End.IsSemisimple.sub_of_commute (Commute.one_right _) (hS.pow n) End.isSemisimple_id
    obtain ⟨_,hy,u,rfl⟩ := mem_closure_iff.mp hs U hU (hu s hpow)
    exact hx (mem_iUnion.mpr ⟨u,hy⟩)
  obtain ⟨V,hV,h0,havoid⟩ := SchwartzBruhat.exists_isClopen_between
    (isCompact_singleton (x := 0)) hbad.isClosed.isOpen_compl (singleton_subset_iff.mpr hzero)
  have hc1 : C 1 ∈ V := by
    have he : C 1 = 0 := by
      unfold C
      rw [sub_self, leftRegularCoefficients_eq_zero_iff]
      exact IsNilpotent.zero
    rw [he]
    exact h0 rfl
  have hrep (x : R) (hx : x ∈ B.domain ∩ P ⁻¹' V) :
      ∃ u : Rˣ, conjugationHomeomorph u x ∈ B.reps ∩ P ⁻¹' V := by
    obtain ⟨u,hu⟩ := B.covers x hx.1
    exact ⟨u,hu,show P (conjugationHomeomorph u x) ∈ V from (hconj u x).symm ▸ hx.2⟩
  let D : KPPowerDomain n (K ∩ C ⁻¹' V) := {
    domain := B.domain ∩ P ⁻¹' V
    clopen := B.clopen.inter (hV.preimage hP)
    units := fun x hx => B.units x hx.1
    stable := fun u x hx => ⟨B.stable u x hx.1, by
      change P (conjugationHomeomorph u x) ∈ V
      rw [hconj]; exact hx.2⟩
    contains := fun x hx => ⟨B.contains x hx.1, hx.2⟩
    reps := B.reps ∩ P ⁻¹' V
    compact := B.compact.inter_right (hV.preimage hP).1
    subset := fun _ hx => ⟨B.subset hx.1, hx.2⟩
    covers := hrep }
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp h1) (hC.continuousAt (hV.2.mem_nhds hc1)),
    D, fun x hx => ?_⟩
  obtain ⟨u,hy,hv⟩ := hrep x hx
  have ho' : conjugationHomeomorph u x ∈ O := by
    by_contra h
    exact havoid hv ⟨_,⟨hy,h⟩,rfl⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp ho'
  refine ⟨v * u, ?_⟩
  rw [conjugationHomeomorph_mul]
  exact hv

/-- Simultaneous power transfer at all regular roots with regular power for tests
whose projected support is sufficiently close to one. -/
def KPSmallPowerTransferStatement : Prop :=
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
    (∀ s : Rˣ, s ^ n = 1 → ∃ y, projection τ y = 1 ∧
      Tendsto p (𝓝[{z : Rˣ | z.val ^ n ∈ regularSet F R}] s) (𝓝 y)) →
    ∃ W ∈ 𝓝 (1 : R), ∀ φ : SchwartzBruhat τ.Extension,
      (∀ a, φ a ≠ 0 → (projection τ a).val ∈ W) →
      ∃ f : SchwartzBruhat R, Function.support (f : R → ℂ) ⊆ {x | IsUnit x} ∧
        ∀ x, KPCoverPowerMatch F (D := D) n p μ φ x f

set_option maxHeartbeats 900000 in
theorem kpSmallPowerTransfer : KPSmallPowerTransferStatement := by
  intro F R A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D n ζ hζ hn hA
  let := D.topology
  intro μ _ p hπ hc hp
  let Q := fun φ => KPCoverPowerMatch F (D := D) n p μ φ
  let U := {x : R | ∀ φ, ∃ f, ∀ᶠ z in 𝓝 x, Q φ z f}
  have hu (s : R) (hs : s ^ n = 1) : s ∈ interior U := by
    have hs' : IsUnit s := (isUnit_pow_iff (by exact_mod_cast hn : n ≠ 0)).mp
      (by rw [hs]; exact isUnit_one)
    let t := hs'.unit
    have ht : t ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hs)
    obtain ⟨T,hT⟩ := kpUniformTorsionGerm D hζ hn hA t ht μ p hπ (hp t ht)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_eventually_nhds.mpr hT] with x hx
    exact fun φ => ⟨T φ, hx.mono (fun _ hz => hz φ)⟩
  have hn' : n ≠ 0 := by exact_mod_cast hn
  obtain ⟨W,hW,B,hB⟩ := kpSmallPowerDomain F (Nat.pos_of_ne_zero hn') isOpen_interior hu
  refine ⟨W,hW,fun φ hφ => ?_⟩
  have hQ : KPOrbitCondition (Q φ) := cover_condition p hc φ
  have hloc : ∀ x ∈ B.domain, (_root_.Algebra.lmul F R x).IsSemisimple →
      ∃ f, ∀ᶠ z in 𝓝 x, Q φ z f := by
    intro x hx _
    obtain ⟨u,hu⟩ := hB x hx
    obtain ⟨f,hf⟩ := (show conjugationHomeomorph u x ∈ U from interior_subset hu) φ
    refine ⟨f, ?_⟩
    filter_upwards [((conjugationHomeomorph u).continuous.tendsto x).eventually hf] with z hz
    simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] using
      hQ.stable u⁻¹ _ _ hz
  obtain ⟨f,hf,hm⟩ := hQ.patch F B hloc
  refine ⟨f, fun x hx => B.units x (hf hx), fun x => ?_⟩
  by_cases hb : x ∈ B.domain
  · exact hm x hb
  have hout (v : Rˣ) : conjugationHomeomorph v x ∉ B.domain := by
    intro hv
    apply hb
    simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] using
      B.stable v⁻¹ _ hv
  intro z hz hx hy
  refine ⟨0, fun u => ?_, (match_zero_power (μ := μ) hx hy).congr_root ?_⟩
  · change 0 = φ _
    symm
    by_contra hu
    apply hout (projection τ u)
    apply B.contains
    have he := hφ _ hu
    simp only [map_mul, map_inv, hπ, Units.val_mul, Units.val_pow_eq_pow_val, hz] at he
    rw [show (conjugationHomeomorph (projection τ u) x) ^ n =
      conjugationHomeomorph (projection τ u) (x ^ n) from
        (map_pow (unitConjugationAlgEquiv (F := F) (projection τ u)) x n).symm]
    exact he
  · intro v
    exact (show f (conjugationHomeomorph v x) = 0 from
      by_contra fun hne => hout v (hf hne)).symm

#check KPSmallPowerTransferStatement
end Langlands.KazhdanPatterson
