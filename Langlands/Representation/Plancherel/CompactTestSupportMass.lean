import Langlands.Representation.Plancherel.CompactOpenQuotientOrbitVolume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Langlands.Representation.Plancherel.StandardIntertwiningNonvanishing
import Langlands.Representation.Plancherel.SourceGammaIndexProduct
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ParabolicHaar

/-! # The mass of `(P₊ ∩ K) Q` through an opposite-cell integral formula -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Plancherel

variable {G : Type*} [Group G]

/-- The set `K ∩ (P₊ Q) = { x ∈ K : x = p q, p ∈ P₊, q ∈ Q }`. When `Q ≤ K` it equals
`(P₊ ∩ K) Q`, since then `p = x q⁻¹ ∈ K`. -/
def compactCellSet (K Pp Q : Subgroup G) : Set G :=
  {x | x ∈ K ∧ ∃ p ∈ Pp, ∃ q ∈ Q, x = p * q}

/-- `compactCellSet K P₊ Q = K ∩ (P₊ Q)` is stable under left multiplication by `P₊ ∩ K`. -/
theorem mul_mem_compactCellSet_iff {K Pp Q : Subgroup G} {y x : G} (hyP : y ∈ Pp)
    (hyK : y ∈ K) : y * x ∈ compactCellSet K Pp Q ↔ x ∈ compactCellSet K Pp Q := by
  constructor
  · rintro ⟨hK, p, hp, q, hq, he⟩
    refine ⟨?_, y⁻¹ * p, Pp.mul_mem (Pp.inv_mem hyP) hp, q, hq, ?_⟩
    · have := K.mul_mem (K.inv_mem hyK) hK
      rwa [inv_mul_cancel_left] at this
    · rw [mul_assoc, ← he, inv_mul_cancel_left]
  · rintro ⟨hK, p, hp, q, hq, he⟩
    exact ⟨K.mul_mem hyK hK, y * p, Pp.mul_mem hyP hp, q, hq, by rw [he, mul_assoc]⟩

/-- For `v` in the opposite subgroup `O` and in `K`, and `k ∈ K ∩ P`, the product `k v` lies in
`compactCellSet K P₊ Q = K ∩ (P₊ Q)` exactly when `v ∈ Q` and `k ∈ compactCellSet K P₊ Q`. -/
theorem mul_mem_compactCellSet_iff_of_opposite {K P O Pp Q : Subgroup G} (hPpP : Pp ≤ P)
    (hdisj : ∀ x ∈ P, x ∈ O → x = 1)
    (hQdec : ∀ q ∈ Q, ∃ q₁ ∈ P ⊓ Q, ∃ q₂ ∈ O ⊓ Q, q = q₁ * q₂)
    {k v : G} (hkK : k ∈ K) (hkP : k ∈ P) (hvO : v ∈ O) (hvK : v ∈ K) :
    k * v ∈ compactCellSet K Pp Q ↔ v ∈ Q ∧ k ∈ compactCellSet K Pp Q := by
  constructor
  · rintro ⟨-, p, hp, q, hq, he⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hQdec q hq
    have hk' : k = p * (q₁ * q₂) * v⁻¹ := by rw [← he, mul_inv_cancel_right]
    have hz : (p * q₁)⁻¹ * k = q₂ * v⁻¹ := by rw [hk']; group
    have h1 : (p * q₁)⁻¹ * k = 1 :=
      hdisj _ (P.mul_mem (P.inv_mem (P.mul_mem (hPpP hp) hq₁.1)) hkP)
        (hz ▸ O.mul_mem hq₂.1 (O.inv_mem hvO))
    have hk : k = p * q₁ := by rwa [inv_mul_eq_one, eq_comm] at h1
    have hv : v = q₂ := by
      rw [h1, eq_comm, mul_inv_eq_one] at hz
      exact hz.symm
    exact ⟨hv ▸ hq₂.2, hkK, p, hp, q₁, hq₁.2, hk⟩
  · rintro ⟨hvQ, -, p, hp, q, hq, he⟩
    exact ⟨K.mul_mem hkK hvK, p, hp, q * v, Q.mul_mem hq hvQ, by rw [he, mul_assoc]⟩

section Cell

variable [MeasurableSpace G] [MeasurableMul₂ G]
  {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]

/-- **Mass of `(P₊ ∩ K) Q`.** Let `μ` be a left invariant measure on `G` with `μ(K) < ∞`, and
suppose that compact integrals of left `P ∩ K`-invariant functions supported on `P (O ∩ K)` are
`c` times their integrals over `O ∩ K` against `ν` (`hcell`). Let `ι : H → G` be a homomorphism
into `K ∩ P` with a right invariant probability measure `μ'` on `H`, and `U ≤ P₊` a subgroup
normalized by `ι(H)` such that every `p ∈ K ∩ P` has `ι(h)⁻¹ p ∈ U` for some `h` (`hPK`; since
`ι(H) ⊆ K ∩ P` and `U ≤ P`, this says `K ∩ P = ι(H) (U ∩ K)`). If `P₊ ≤ P`, `P ∩ O = 1`, `Q ≤ K`
and `Q = (Q ∩ P)(Q ∩ O)`, then, for `S = compactCellSet K P₊ Q = (P₊ ∩ K) Q`,
`μ(S) = c · ν(O ∩ Q) · μ'{h : ι(h) ∈ S}`. -/
theorem measureReal_compactCellSet_eq (μ : Measure G) [IsMulLeftInvariant μ]
    {K P O Pp U Q : Subgroup G} (hμK : μ K ≠ ⊤) (hKm : MeasurableSet (K : Set G))
    (ν : Measure O) (c : ℂ)
    (hcell : ∀ f : G → ℂ, StronglyMeasurable f →
      (∀ p : P, (p : G) ∈ K → ∀ g : G, f ((p : G) * g) = f g) →
      (∀ g : G, f g ≠ 0 → ∃ p : P, ∃ v : O, (v : G) ∈ K ∧ g = (p : G) * (v : G)) →
      (∫ g in (K : Set G), f g ∂μ) = c * ∫ v in {v : O | (v : G) ∈ K}, f (v : G) ∂ν)
    (ι : H →* G) (hι : Measurable ι) (μ' : Measure H) [IsProbabilityMeasure μ']
    [IsMulRightInvariant μ']
    (hιK : ∀ h, ι h ∈ K) (hιP : ∀ h, ι h ∈ P) (hPpP : Pp ≤ P) (hQK : Q ≤ K)
    (hdisj : ∀ x ∈ P, x ∈ O → x = 1)
    (hQdec : ∀ q ∈ Q, ∃ q₁ ∈ P ⊓ Q, ∃ q₂ ∈ O ⊓ Q, q = q₁ * q₂)
    (hUPp : U ≤ Pp) (hUnorm : ∀ h, ∀ u ∈ U, ι h * u * (ι h)⁻¹ ∈ U)
    (hPK : ∀ p ∈ P, p ∈ K → ∃ h, (ι h)⁻¹ * p ∈ U)
    (hS : MeasurableSet (compactCellSet K Pp Q)) (hQm : MeasurableSet (Q : Set G)) :
    (μ.real (compactCellSet K Pp Q) : ℂ) =
      c * ((ν.real {v : O | (v : G) ∈ Q} : ℂ) *
        (μ'.real (ι ⁻¹' compactCellSet K Pp Q) : ℂ)) := by
  set S := compactCellSet K Pp Q with hSdef
  let F : H × G → ℂ := fun x => S.indicator (fun _ => (1 : ℂ)) (ι x.1 * x.2)
  have hmul : Measurable fun x : H × G => ι x.1 * x.2 :=
    (hι.comp measurable_fst).mul measurable_snd
  have hFm : Measurable F := (measurable_const.indicator hS).comp hmul
  let f : G → ℂ := fun g => ∫ h, F (h, g) ∂μ'
  have hf : StronglyMeasurable f := hFm.stronglyMeasurable.integral_prod_left'
  -- left invariance under `P ∩ K`
  have hinv : ∀ p : P, (p : G) ∈ K → ∀ g : G, f ((p : G) * g) = f g := by
    intro p hpK g
    obtain ⟨h₀, hu⟩ := hPK p p.2 hpK
    set u := (ι h₀)⁻¹ * (p : G) with hudef
    have huK : u ∈ K := K.mul_mem (K.inv_mem (hιK h₀)) hpK
    have hp : (p : G) = ι h₀ * u := by rw [hudef, mul_inv_cancel_left]
    have h1 : f ((p : G) * g) = ∫ h, F (h, u * g) ∂μ' := by
      have := integral_mul_right_eq_self (μ := μ') (fun h => F (h, u * g)) h₀
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      simp only [F, map_mul, hp, mul_assoc]
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have hy : ι h * u * (ι h)⁻¹ ∈ Pp := hUPp (hUnorm h u hu)
    have hyK : ι h * u * (ι h)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem (hιK h) huK) (K.inv_mem (hιK h))
    have he : ι h * (u * g) = (ι h * u * (ι h)⁻¹) * (ι h * g) := by group
    simp only [F]
    rw [he]
    by_cases hx : ι h * g ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((mul_mem_compactCellSet_iff hy hyK).2 hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h' => hx ((mul_mem_compactCellSet_iff hy hyK).1 h'))]
  -- support in `P (O ∩ K)`
  have hsupp : ∀ g : G, f g ≠ 0 →
      ∃ p : P, ∃ v : O, (v : G) ∈ K ∧ g = (p : G) * (v : G) := by
    intro g hg
    by_contra hno
    apply hg
    have hz : ∀ h, F (h, g) = 0 := by
      intro h
      simp only [F]
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨-, p, hp, q, hq, he⟩
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hQdec q hq
      apply hno
      refine ⟨⟨(ι h)⁻¹ * p * q₁, P.mul_mem (P.mul_mem (P.inv_mem (hιP h)) (hPpP hp)) hq₁.1⟩,
        ⟨q₂, hq₂.1⟩, hQK hq₂.2, ?_⟩
      change g = (ι h)⁻¹ * p * q₁ * q₂
      rw [show (ι h)⁻¹ * p * q₁ * q₂ = (ι h)⁻¹ * (p * (q₁ * q₂)) by group, ← he,
        inv_mul_cancel_left]
    simp only [f, hz, integral_zero]
  have hcf := hcell f hf hinv hsupp
  -- the left side
  have hT : MeasurableSet (ι ⁻¹' S) := hι hS
  have hleft : (∫ g in (K : Set G), f g ∂μ) = (μ.real S : ℂ) := by
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hμK
    have hint : Integrable (Function.uncurry fun g h => F (h, g)) ((μ.restrict K).prod μ') := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
      · exact (hFm.comp measurable_swap).aestronglyMeasurable
      · simp only [Function.uncurry, F]
        by_cases hx : ι x.2 * x.1 ∈ S
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
    change (∫ g in (K : Set G), ∫ h, F (h, g) ∂μ' ∂μ) = _
    rw [integral_integral_swap hint]
    have hin : ∀ h, (∫ g in (K : Set G), F (h, g) ∂μ) = (μ.real S : ℂ) := by
      intro h
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · have := integral_mul_left_eq_self (μ := μ) (fun x => S.indicator (fun _ => (1 : ℂ)) x)
          (ι h)
        simp only [F]
        rw [this, integral_indicator_const _ hS, Complex.real_smul, mul_one]
      · intro g hg
        simp only [F]
        refine Set.indicator_of_notMem (fun hS' => hg ?_) _
        have := K.mul_mem (K.inv_mem (hιK h)) hS'.1
        rwa [inv_mul_cancel_left] at this
    simp only [hin, integral_const, probReal_univ, one_smul]
  -- the right side
  have hval : ∀ v : O, (v : G) ∈ K →
      f v = {w : O | (w : G) ∈ Q}.indicator (fun _ => (μ'.real (ι ⁻¹' S) : ℂ)) v := by
    intro v hvK
    have hpt : ∀ h, F (h, v) =
        {w : O | (w : G) ∈ Q}.indicator (fun _ => (ι ⁻¹' S).indicator (fun _ => (1 : ℂ)) h) v := by
      intro h
      simp only [F]
      by_cases hvQ : (v : G) ∈ Q
      · rw [Set.indicator_of_mem (show v ∈ {w : O | (w : G) ∈ Q} from hvQ)]
        by_cases hh : ι h ∈ S
        · rw [Set.indicator_of_mem (show h ∈ ι ⁻¹' S from hh),
            Set.indicator_of_mem ((mul_mem_compactCellSet_iff_of_opposite hPpP hdisj hQdec
              (hιK h) (hιP h) v.2 hvK).2 ⟨hvQ, hh⟩)]
        · rw [Set.indicator_of_notMem (show h ∉ ι ⁻¹' S from hh)]
          exact Set.indicator_of_notMem (fun h' => hh ((mul_mem_compactCellSet_iff_of_opposite
            hPpP hdisj hQdec (hιK h) (hιP h) v.2 hvK).1 h').2) _
      · rw [Set.indicator_of_notMem (show v ∉ {w : O | (w : G) ∈ Q} from hvQ)]
        exact Set.indicator_of_notMem (fun h' => hvQ ((mul_mem_compactCellSet_iff_of_opposite
          hPpP hdisj hQdec (hιK h) (hιP h) v.2 hvK).1 h').1) _
    simp only [f, hpt]
    by_cases hvQ : (v : G) ∈ Q
    · simp only [Set.indicator_of_mem (show v ∈ {w : O | (w : G) ∈ Q} from hvQ)]
      rw [integral_indicator_const _ hT, Complex.real_smul, mul_one]
    · simp only [Set.indicator_of_notMem (show v ∉ {w : O | (w : G) ∈ Q} from hvQ), integral_zero]
  have hKO : MeasurableSet {v : O | (v : G) ∈ K} := measurable_subtype_coe hKm
  have hQO : MeasurableSet {v : O | (v : G) ∈ Q} := measurable_subtype_coe hQm
  have hright : (∫ v in {v : O | (v : G) ∈ K}, f (v : G) ∂ν) =
      (ν.real {v : O | (v : G) ∈ Q} : ℂ) * (μ'.real (ι ⁻¹' S) : ℂ) := by
    rw [setIntegral_congr_fun hKO (fun v hv => hval v hv), setIntegral_indicator hQO,
      setIntegral_const, Complex.real_smul]
    congr 3
    ext v
    exact ⟨fun h => h.2, fun h => ⟨hQK h, h⟩⟩
  rw [← hleft, hcf, hright]

end Cell

/-! ### The quotient mass of the test orbit -/

section QuotientOrbit

open QuotientIntegration
open scoped ENNReal

/-- The relative index of the traces of `Q ≤ K` on the source of a homomorphism is the relative
index of their traces on its range. -/
theorem relIndex_comap_eq_relIndex_inf_range {H : Type*} [Group H] (ι : H →* G)
    {Q K : Subgroup G} (hQK : Q ≤ K) :
    (Q.comap ι).relIndex (K.comap ι) = (Q ⊓ ι.range).relIndex (K ⊓ ι.range) := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_comm ι.range,
    ← Subgroup.inf_relIndex_right Q,
    ← Subgroup.inf_relIndex_right (Q ⊓ ι.range)]
  congr 1
  ext x
  simp only [Subgroup.mem_inf, MonoidHom.mem_range]
  have := @hQK x
  tauto

variable [TopologicalSpace G]

/-- A left invariant measure on a closed embedded group, of mass one on the trace of a compact
open subgroup `K`, gives the trace of an open subgroup `Q ≤ K` the inverse of the relative index
of the traces on the range. -/
theorem measure_comap_eq_inv_relIndex [IsTopologicalGroup G]
    {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [μ.IsMulLeftInvariant] (ι : H →* G) (hι : Topology.IsClosedEmbedding (ι : H → G))
    (K Q : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hQK : Q ≤ K)
    (hμ : μ {h | ι h ∈ K} = 1) :
    μ {h | ι h ∈ Q} =
      (((Q.toSubgroup ⊓ ι.range).relIndex (K.toSubgroup ⊓ ι.range) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hfin : (Q.toSubgroup.comap ι).relIndex (K.toSubgroup.comap ι) ≠ 0 := by
    have : ((Q.toSubgroup.comap ι).subgroupOf (K.toSubgroup.comap ι)).FiniteIndex :=
      Haar.finiteIndex_subgroupOf_compact_open _ _ (hι.isCompact_preimage hK)
        (Q.isOpen.preimage hι.continuous)
    exact Subgroup.FiniteIndex.index_ne_zero
  rw [← relIndex_comap_eq_relIndex_inf_range ι hQK]
  exact HarishChandraSchwartz.measure_eq_inv_relIndex μ
    (Z := Q.toSubgroup.comap ι) (Y := K.toSubgroup.comap ι) (fun _ hx => hQK hx)
    ((Q.isOpen.preimage hι.continuous).measurableSet) hfin hμ

/-- **Quotient mass of the test orbit.** Let `U, U', N` be closed subgroups of a locally
compact nonarchimedean group with `N ≤ U'` normalized by `U'` and `U ∩ N = 1`, and let `Q ≤ K`
be compact open subgroups such that `K ∩ U' = (K ∩ U ∩ U')(K ∩ N)` and
`Q ∩ U' = (Q ∩ U ∩ U')(Q ∩ N)`. Normalize left Haar measures on `U'`, `U ∩ U'` (also right
invariant) and `N` to give their traces of `K` mass one, and let `ν` be a compatible measure on
`(U ∩ U') \ U'`. Then the image of `Q ∩ U'` in `(U ∩ U') \ U'` has the mass of `Q ∩ N`. -/
theorem measureReal_sourceTestOrbit_eq [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U U' N : Subgroup G} (hU : IsClosed (U : Set G)) (hU' : IsClosed (U' : Set G))
    (hN : IsClosed (N : Set G)) (hNU' : N ≤ U')
    (hnorm : ∀ x ∈ U', ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hUN : ∀ x ∈ U, x ∈ N → x = 1)
    (K Q : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hQK : Q ≤ K)
    (hKdec : ∀ x ∈ K.toSubgroup ⊓ U', ∃ b ∈ K.toSubgroup ⊓ (U ⊓ U'),
      ∃ n ∈ K.toSubgroup ⊓ N, x = b * n)
    (hQdec : ∀ x ∈ Q.toSubgroup ⊓ U', ∃ b ∈ Q.toSubgroup ⊓ (U ⊓ U'),
      ∃ n ∈ Q.toSubgroup ⊓ N, x = b * n)
    [MeasurableSpace U'] [BorelSpace U'] [MeasurableSpace (U.subgroupOf U')]
    [BorelSpace (U.subgroupOf U')] [MeasurableSpace N] [BorelSpace N]
    (μ' : Measure U') [μ'.IsMulLeftInvariant]
    (μI : Measure (U.subgroupOf U')) [IsHaarMeasure μI] [μI.IsMulRightInvariant]
    (μN : Measure N) [μN.IsMulLeftInvariant]
    (h1' : μ' {x | (x : G) ∈ K} = 1) (h1I : μI {x | ((x : U') : G) ∈ K} = 1)
    (h1N : μN {x | (x : G) ∈ K} = 1)
    [MeasurableSpace (Induction.LeftQuotient (U.subgroupOf U'))]
    [BorelSpace (Induction.LeftQuotient (U.subgroupOf U'))]
    (ν : Measure (Induction.LeftQuotient (U.subgroupOf U')))
    (hν : IsCompatible (U.subgroupOf U') μ' μI ν) :
    (ν (StandardIntertwining.sourceTestOrbit U U' Q)).toReal =
      (μN {x | (x : G) ∈ Q}).toReal := by
  have hQc : IsCompact (Q : Set G) := hK.of_isClosed_subset Q.isClosed hQK
  have hIc : IsClosed ((U.subgroupOf U' : Subgroup U') : Set U') :=
    hU.preimage continuous_subtype_val
  have hmass := measureReal_compactOpenQuotientOrbit hIc
    (StandardIntertwining.targetCompactOpen U' Q)
    (StandardIntertwining.targetCompactOpen_isCompact U' hU' Q hQc) μ' μI ν hν
  let ιI : U.subgroupOf U' →* G := U'.subtype.comp (U.subgroupOf U').subtype
  have hrangeI : ιI.range = U ⊓ U' := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype]
  have hembI : Topology.IsClosedEmbedding (ιI : U.subgroupOf U' → G) :=
    hU'.isClosedEmbedding_subtypeVal.comp hIc.isClosedEmbedding_subtypeVal
  have e' : μ' {x | U'.subtype x ∈ Q} =
      (((Q.toSubgroup ⊓ U').relIndex (K.toSubgroup ⊓ U') : ℕ) : ℝ≥0∞)⁻¹ := by
    have := measure_comap_eq_inv_relIndex μ' U'.subtype hU'.isClosedEmbedding_subtypeVal
      K Q hK hQK h1'
    rwa [Subgroup.range_subtype] at this
  have eI : μI {x | ιI x ∈ Q} =
      (((Q.toSubgroup ⊓ (U ⊓ U')).relIndex (K.toSubgroup ⊓ (U ⊓ U')) : ℕ) : ℝ≥0∞)⁻¹ := by
    have := measure_comap_eq_inv_relIndex μI ιI hembI K Q hK hQK h1I
    rwa [hrangeI] at this
  have eN : μN {x | N.subtype x ∈ Q} =
      (((Q.toSubgroup ⊓ N).relIndex (K.toSubgroup ⊓ N) : ℕ) : ℝ≥0∞)⁻¹ := by
    have := measure_comap_eq_inv_relIndex μN N.subtype hN.isClosedEmbedding_subtypeVal
      K Q hK hQK h1N
    rwa [Subgroup.range_subtype] at this
  have hprod := SourceGammaIndexProduct.relIndex_inf_eq_mul (X := U') (Bs := U ⊓ U') (N := N)
    (K := K.toSubgroup) (H := Q.toSubgroup) hNU' inf_le_right hnorm
    (fun b hb hbN => hUN b (Subgroup.mem_inf.mp hb).1 hbN) hQK hKdec hQdec
  have hbfin : μI {x | ιI x ∈ Q} ≠ ⊤ := (hembI.isCompact_preimage hQc).measure_lt_top.ne
  rw [eI, ENNReal.inv_ne_top, Nat.cast_ne_zero] at hbfin
  have hb : ((Q.toSubgroup ⊓ (U ⊓ U')).relIndex (K.toSubgroup ⊓ (U ⊓ U')) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hbfin
  refine hmass.trans ?_
  change (μ' {x | U'.subtype x ∈ Q}).toReal / (μI {x | ιI x ∈ Q}).toReal =
    (μN {x | N.subtype x ∈ Q}).toReal
  rw [e', eI, eN, hprod]
  simp only [Nat.cast_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [mul_inv_rev, mul_div_assoc, div_self (inv_ne_zero hb), mul_one]

end QuotientOrbit

end Langlands.Plancherel
