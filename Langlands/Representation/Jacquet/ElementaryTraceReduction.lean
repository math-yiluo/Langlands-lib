import Langlands.Representation.Jacquet.ElementaryTrace
import Langlands.Representation.Jacquet.TwistedIwahoriContractionTrace
import Langlands.Representation.Jacquet.IwahoriModulusIndex
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.BaseChange.RegularElementaryTraceReduction
import Langlands.HarmonicAnalysis.Distribution.RenardModularProof

/-!
# Elementary traces through compression on a factorized level

This module computes the twisted trace of an elementary test function on the
factorized level `J` (`twistedDistribution_elementaryTest_of_level`), the input of the
proofs of `ElementaryTraceStatement` and `TwistedElementaryTraceStatement`
(Labesse 1990, Prop. 4 and its twisted form). The elementary test function of `K` is a sum, over the
cosets of `J` in `K`, of twisted translates of the indicator of the double coset
`J t J`. Each translate has the same twisted trace, and the twisted trace of the
double-coset indicator is computed by compression on the `J`-fixed vectors. The
compressed trace passes to the `J ∩ M`-fixed Jacquet coinvariants by
`trace_compressedAction_mul_twist_of_iwahoriContraction`, and the coset count
`[J : J ∩ t J t⁻¹]` is the Iwahori index, which inverts the Haar modulus of `t` on `N`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Jacquet

open BaseChange MeasureTheory HarmonicAnalysis Hecke.TestFunction
open Shimura (CompactOpenLevel)
open scoped NNReal

section Support

variable {G : Type*} [Group G] [TopologicalSpace G]
  {K J : CompactOpenLevel G} {N M Nbar : Subgroup G} {t : G} {σ : MulAut G}

/-- Twisted conjugation by an element of `J` preserves the `J`-support. -/
theorem twistedConj_mem_elementarySupport {x j : G} (hj : j ∈ J.subgroup)
    (hx : x ∈ elementarySupport J M t σ) :
    j⁻¹ * x * σ j ∈ elementarySupport J M t σ := by
  obtain ⟨k, hk, m, hm, rfl⟩ := hx
  refine ⟨k * j, J.subgroup.mul_mem hk hj, m, hm, ?_⟩
  rw [map_mul]
  group

namespace IsElementaryTraceLevel

variable (hlev : IsElementaryTraceLevel K J N M Nbar t σ)
include hlev

/-- The two levels have the same intersection with `M`, as subgroups of `M`. -/
theorem comap_eq : K.subgroup.comap M.subtype = J.subgroup.comap M.subtype := by
  ext m
  change (m : G) ∈ K.subgroup ↔ (m : G) ∈ J.subgroup
  constructor
  · intro hm
    have h : (m : G) ∈ K.subgroup ⊓ M := ⟨hm, m.property⟩
    rw [← hlev.levi_eq] at h
    exact h.1
  · intro hm
    have h : (m : G) ∈ J.subgroup ⊓ M := ⟨hm, m.property⟩
    rw [hlev.levi_eq] at h
    exact h.1

/-- A point whose twisted conjugate by an element of `K` lies in the `J`-support lies in
the `K`-support. -/
theorem mem_of_twistedConj {x k : G} (hk : k ∈ K.subgroup)
    (hx : k⁻¹ * x * σ k ∈ elementarySupport J M t σ) :
    x ∈ elementarySupport K M t σ := by
  obtain ⟨j, hj, m, hm, he⟩ := hx
  have hmK : m ∈ K.subgroup ⊓ M := by
    rw [← hlev.levi_eq]
    exact hm
  refine ⟨j * k⁻¹, K.subgroup.mul_mem (hlev.le hj) (K.subgroup.inv_mem hk), m, hmK, ?_⟩
  have hx' : x = k * (j⁻¹ * m * t * σ j) * (σ k)⁻¹ := by
    rw [← he]
    group
  rw [hx', map_mul, map_inv]
  group

/-- Every point of the `K`-support has a twisted conjugate by an element of `K` in the
`J`-support. -/
theorem exists_twistedConj {x : G} (hx : x ∈ elementarySupport K M t σ) :
    ∃ k ∈ K.subgroup, k⁻¹ * x * σ k ∈ elementarySupport J M t σ := by
  obtain ⟨k, hk, m, hm, rfl⟩ := hx
  have hmJ : m ∈ J.subgroup ⊓ M := by
    rw [hlev.levi_eq]
    exact hm
  refine ⟨k⁻¹, K.subgroup.inv_mem hk, 1, J.subgroup.one_mem, m, hmJ, ?_⟩
  rw [map_inv, map_one]
  group

/-- Two elements of `K` twisting a point into the `J`-support lie in the same left coset
of `J`: this is the transporter condition. -/
theorem inv_mul_mem {x k k' : G} (hk : k ∈ K.subgroup) (hk' : k' ∈ K.subgroup)
    (hx : k⁻¹ * x * σ k ∈ elementarySupport J M t σ)
    (hx' : k'⁻¹ * x * σ k' ∈ elementarySupport J M t σ) :
    k⁻¹ * k' ∈ J.subgroup := by
  obtain ⟨j, hj, m, hm, he⟩ := hx
  obtain ⟨j', hj', m', hm', he'⟩ := hx'
  have hmK : m ∈ K.subgroup ⊓ M := by
    rw [← hlev.levi_eq]
    exact hm
  have hm'K : m' ∈ K.subgroup ⊓ M := by
    rw [← hlev.levi_eq]
    exact hm'
  have hcK : j * k⁻¹ * k' * j'⁻¹ ∈ K.subgroup :=
    K.subgroup.mul_mem (K.subgroup.mul_mem (K.subgroup.mul_mem (hlev.le hj)
      (K.subgroup.inv_mem hk)) hk') (K.subgroup.inv_mem (hlev.le hj'))
  have hx₀ : x = k * (j⁻¹ * m * t * σ j) * (σ k)⁻¹ := by
    rw [← he]
    group
  have hm't : m' * t = j' * (k'⁻¹ * x * σ k') * (σ j')⁻¹ := by
    rw [he']
    group
  have hcJ : j * k⁻¹ * k' * j'⁻¹ ∈ J.subgroup := by
    refine hlev.transporter _ hcK m hmK m' hm'K ?_
    rw [hm't, hx₀]
    simp only [map_mul, map_inv]
    group
  have e : k⁻¹ * k' = j⁻¹ * (j * k⁻¹ * k' * j'⁻¹) * j' := by group
  rw [e]
  exact J.subgroup.mul_mem (J.subgroup.mul_mem (J.subgroup.inv_mem hj) hcJ) hj'

/-- The indicator of the `K`-support is the sum over the cosets `k J` of `J` in `K` of
the indicator of the `J`-support at the twisted conjugate `k⁻¹ x σ(k)`. -/
theorem indicator_eq_sum [Fintype (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup)] (x : G) :
    (elementarySupport K M t σ).indicator (fun _ => (1 : ℂ)) x =
      ∑ q : K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup,
        (elementarySupport J M t σ).indicator (fun _ => (1 : ℂ))
          (((q.out : K.subgroup) : G)⁻¹ * x * σ (q.out : K.subgroup)) := by
  classical
  by_cases hx : x ∈ elementarySupport K M t σ
  · obtain ⟨k, hk, hkx⟩ := hlev.exists_twistedConj hx
    let q₀ : K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup := QuotientGroup.mk ⟨k, hk⟩
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single q₀]
    · have hj : k⁻¹ * ((q₀.out : K.subgroup) : G) ∈ J.subgroup := by
        have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀).symm
        rw [Subgroup.mem_subgroupOf] at h
        simpa using h
      have e : ((q₀.out : K.subgroup) : G)⁻¹ * x * σ (q₀.out : K.subgroup) =
          (k⁻¹ * (q₀.out : K.subgroup))⁻¹ * (k⁻¹ * x * σ k) *
            σ (k⁻¹ * (q₀.out : K.subgroup)) := by
        simp only [map_mul, map_inv]
        group
      rw [e, Set.indicator_of_mem (twistedConj_mem_elementarySupport hj hkx)]
    · intro q _ hq
      rw [Set.indicator_of_notMem]
      intro hqx
      apply hq
      have h := hlev.inv_mul_mem (q.out : K.subgroup).property hk hqx hkx
      refine (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr ?_)
      rw [Subgroup.mem_subgroupOf]
      simpa using h
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Set.indicator_of_notMem hx]
    symm
    apply Finset.sum_eq_zero
    intro q _
    rw [Set.indicator_of_notMem]
    intro hqx
    exact hx (hlev.mem_of_twistedConj (q.out : K.subgroup).property hqx)

end IsElementaryTraceLevel

end Support

section TestFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact open level has finitely many cosets of a smaller open level. -/
theorem finite_quotient_compactOpenLevel (K J : CompactOpenLevel G) :
    Finite (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup) := by
  have : CompactSpace K.subgroup := isCompact_iff_compactSpace.mp K.isCompact
  exact Subgroup.quotient_finite_of_isOpen _
    (K.subgroup.subgroupOf_isOpen J.subgroup J.openSubgroup.isOpen)

variable [T2Space G] [MeasurableSpace G]
  {K J : CompactOpenLevel G} {N M Nbar : Subgroup G} {t : G} {σ : MulAut G}

/-- The elementary test function of `K` is `μ(K)⁻¹` times the sum over the cosets `k J`
of the twisted translates `x ↦ 1_{J t J}(k⁻¹ x σ(k))` of the double-coset indicator. -/
theorem IsElementaryTraceLevel.elementaryTest_eq_sum
    (hlev : IsElementaryTraceLevel K J N M Nbar t σ)
    [Fintype (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup)]
    (μ : Measure G) (hM : IsClosed (M : Set G)) (hσ : Continuous σ)
    (hopen : IsOpen (elementarySupport K M t σ)) :
    elementaryTest K M t σ μ hM hσ hopen =
      ((μ (K.subgroup : Set G)).toReal : ℂ)⁻¹ •
        ∑ q : K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup,
          leftTranslate ((q.out : K.subgroup) : G) (rightTranslate (σ (q.out : K.subgroup))
            (doubleCosetIndicator J.openSubgroup J.isCompact t)) := by
  have hS : doubleCosetSet J.openSubgroup t = elementarySupport J M t σ := hlev.doubleCoset.symm
  ext x
  simp only [elementaryTest_apply, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, leftTranslate_apply, rightTranslate_apply,
    doubleCosetIndicator_apply, hS]
  rw [hlev.indicator_eq_sum x]

end TestFunction

section Operators

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (N M : Subgroup G) (hMN : M ≤ Subgroup.normalizer (N : Set G))

/-- Restrictions of equal endomorphisms to equal submodules have equal traces. -/
theorem trace_restrict_congr {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f f' : Module.End ℂ W} (hff' : f = f') {p q : Submodule ℂ W} (hpq : p = q)
    (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f' x ∈ q) :
    LinearMap.trace ℂ p (f.restrict hp) = LinearMap.trace ℂ q (f'.restrict hq) := by
  subst hff' hpq
  rfl

variable {σ : MulAut G}

/-- The composite of the descended intertwiner and the action of `t` preserves the
`K ∩ M`-fixed coinvariants. -/
theorem mapsTo_twistedElementaryJacquet (K : Subgroup G)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) (hσN : ∀ g, σ g ∈ N ↔ g ∈ N)
    (hσM : ∀ g, σ g ∈ M ↔ g ∈ M) (hσK : ∀ g, σ g ∈ K ↔ g ∈ K) (t : Subgroup.center M) :
    ∀ x ∈ fixedVectors (action ρ N M hMN) (K.comap M.subtype),
      (action ρ N M hMN t.val * coinvariantTwist ρ N A hσN) x ∈
        fixedVectors (action ρ N M hMN) (K.comap M.subtype) := fun x hx =>
  (twistedElementaryJacquetAction ρ N M hMN K A hσN hσM hσK t ⟨x, hx⟩).property

/-- The twisted elementary Jacquet operator is the restriction of the composite of the
descended intertwiner and the action of `t`. -/
theorem twistedElementaryJacquetAction_eq_restrict (K : Subgroup G)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) (hσN : ∀ g, σ g ∈ N ↔ g ∈ N)
    (hσM : ∀ g, σ g ∈ M ↔ g ∈ M) (hσK : ∀ g, σ g ∈ K ↔ g ∈ K) (t : Subgroup.center M) :
    twistedElementaryJacquetAction ρ N M hMN K A hσN hσM hσK t =
      (action ρ N M hMN t.val * coinvariantTwist ρ N A hσN).restrict
        (mapsTo_twistedElementaryJacquet ρ N M hMN K A hσN hσM hσK t) :=
  LinearMap.ext fun _ => rfl

/-- The trace of the twisted elementary Jacquet operator depends on the level only
through its intersection with `M`. -/
theorem trace_twistedElementaryJacquetAction_congr {K K' : Subgroup G}
    (hKK' : K.comap M.subtype = K'.comap M.subtype)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) (hσN : ∀ g, σ g ∈ N ↔ g ∈ N)
    (hσM : ∀ g, σ g ∈ M ↔ g ∈ M) (hσK : ∀ g, σ g ∈ K ↔ g ∈ K)
    (hσK' : ∀ g, σ g ∈ K' ↔ g ∈ K') (t : Subgroup.center M) :
    LinearMap.trace ℂ _ (twistedElementaryJacquetAction ρ N M hMN K A hσN hσM hσK t) =
      LinearMap.trace ℂ _ (twistedElementaryJacquetAction ρ N M hMN K' A hσN hσM hσK' t) := by
  rw [twistedElementaryJacquetAction_eq_restrict, twistedElementaryJacquetAction_eq_restrict]
  exact trace_restrict_congr rfl (by rw [hKK']) _ _

/-- For the identity automorphism and the identity intertwiner, the twisted elementary
Jacquet operator at a level `K'` has the trace of the ordinary elementary Jacquet
operator at any level `K` with the same intersection with `M`. -/
theorem trace_twistedElementaryJacquetAction_one {K K' : Subgroup G}
    (hKK' : K.comap M.subtype = K'.comap M.subtype)
    (A : ρ.Equiv (ρ.comp (1 : MulAut G).toMonoidHom)) (hA : ∀ v, A v = v)
    (hσN : ∀ g, (1 : MulAut G) g ∈ N ↔ g ∈ N) (hσM : ∀ g, (1 : MulAut G) g ∈ M ↔ g ∈ M)
    (hσK' : ∀ g, (1 : MulAut G) g ∈ K' ↔ g ∈ K') (t : Subgroup.center M) :
    LinearMap.trace ℂ _ (twistedElementaryJacquetAction ρ N M hMN K' A hσN hσM hσK' t) =
      LinearMap.trace ℂ _ (elementaryJacquetAction ρ N M hMN K t) := by
  have htwist : action ρ N M hMN t.val * coinvariantTwist ρ N A hσN = action ρ N M hMN t.val := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := mk_surjective ρ N x
    change action ρ N M hMN t.val (mk ρ N (A v)) = action ρ N M hMN t.val (mk ρ N v)
    rw [hA]
  have hp : ∀ x ∈ fixedVectors (action ρ N M hMN) (K.comap M.subtype),
      action ρ N M hMN t.val x ∈ fixedVectors (action ρ N M hMN) (K.comap M.subtype) :=
    fun x hx => (elementaryJacquetAction ρ N M hMN K t ⟨x, hx⟩).property
  have hK : elementaryJacquetAction ρ N M hMN K t = (action ρ N M hMN t.val).restrict hp :=
    LinearMap.ext fun _ => rfl
  rw [twistedElementaryJacquetAction_eq_restrict, hK]
  exact trace_restrict_congr htwist (by rw [hKK']) _ _

end Operators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (K J : CompactOpenLevel G) (N M Nbar : Subgroup G) (hN : IsClosed (N : Set G))
  (hM : IsClosed (M : Set G)) (hMN : M ≤ Subgroup.normalizer (N : Set G))
  (t : Subgroup.center M)

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The density of the elementary trace is the Iwahori index `[J ∩ N : t (J ∩ N) t⁻¹]`
of a level on which `t` contracts. -/
theorem elementaryTraceDensity_eq_iwahoriIndex
    (h : IsIwahoriContraction J.openSubgroup N M Nbar t.val.val) :
    elementaryTraceDensity N M hN hMN t.val = (iwahoriIndex J.openSubgroup N t.val.val : ℂ) := by
  have hgN : t.val.val ∈ Subgroup.normalizer (N : Set G) := hMN t.val.property
  have h1 := closedNormalizerCharacter_mul_iwahoriIndex J.isCompact hN hgN h.upper
  have h3 : (((HaarModulus.closedNormalizerCharacter N hN ⟨t.val.val, hgN⟩ : ℝ≥0) : ℝ) : ℂ) *
      (iwahoriIndex J.openSubgroup N t.val.val : ℂ) = 1 := by
    have h2 := congrArg (fun z : ℝ≥0 => ((z : ℝ) : ℂ)) h1
    push_cast at h2
    exact h2
  rw [elementaryTraceDensity, complexCharacter_apply]
  exact (eq_inv_of_mul_eq_one_right h3).symm

set_option maxHeartbeats 1000000 in
/-- **Twisted elementary trace on the factorized level.** For a factorized level `J ⊆ K`
of `t`, an automorphism `σ` preserving `J`, `N`, `M`, `Nbar`, and a `σ`-intertwiner `A`
with `A ^ l = 1` (`l > 0`), the twisted trace of the elementary test function of `K` is
the inverse Haar modulus of `t` on `N` times the trace of the twisted elementary Jacquet
operator on the `J ∩ M`-fixed coinvariants. -/
theorem twistedDistribution_elementaryTest_of_level (σ : MulAut G)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) (l : ℕ) (hl : 0 < l)
    (hAl : A.toLinearMap ^ l = 1)
    (hlev : IsElementaryTraceLevel K J N M Nbar t.val.val σ)
    (hσJ : ∀ g, σ g ∈ J.subgroup ↔ g ∈ J.subgroup)
    (hσNbar : ∀ g, σ g ∈ Nbar ↔ g ∈ Nbar)
    (hσ : Continuous σ) (hσN : ∀ g, σ g ∈ N ↔ g ∈ N)
    (hσM : ∀ g, σ g ∈ M ↔ g ∈ M)
    (hopen : IsOpen (elementarySupport K M t.val.val σ)) :
    Module.Finite ℂ (fixedVectors (action ρ N M hMN) (K.subgroup.comap M.subtype)) ∧
    twistedDistribution μ ρ hρ A.toLinearMap (elementaryTest K M t.val.val σ μ hM hσ hopen) =
      elementaryTraceDensity N M hN hMN t.val *
        LinearMap.trace ℂ _ (twistedElementaryJacquetAction ρ N M hMN J.subgroup A hσN hσM hσJ t) := by
  classical
  have hJ : IsCompact (J.openSubgroup : Set G) := J.isCompact
  have hcontr := hlev.contraction
  have hfinJ : FiniteDimensional ℂ (fixedVectors ρ J.subgroup) := hρ.2 J.openSubgroup
  have hcomap := hlev.comap_eq
  have hfinM : FiniteDimensional ℂ
      (fixedVectors (action ρ N M hMN) (J.subgroup.comap M.subtype)) :=
    finiteDimensional_fixedVectors_action_of_iwahoriContraction ρ hρ.1 hJ hcontr hMN hfinJ
  refine ⟨by rw [hcomap]; exact hfinM, ?_⟩
  -- The intertwining relation and the fixed vectors of `J`.
  have hA : ∀ x v, A (ρ x v) = ρ (σ x) (A v) := by
    intro x v
    have h := congrArg (fun f : Module.End ℂ V => f v) (A.isIntertwining' x)
    exact h
  have hAK : ∀ w ∈ fixedVectors ρ J.subgroup, A.toLinearMap w ∈ fixedVectors ρ J.subgroup :=
    fun w hw => twist_mem_fixedVectors ρ σ hσJ A.toLinearMap hA hw
  have hcent : ∀ m ∈ M, m * t.val.val = t.val.val * m := fun m hm =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp t.property ⟨m, hm⟩)
  -- The compressed twisted trace is the trace on the Jacquet fixed space.
  have htr : LinearMap.trace ℂ (fixedVectors ρ J.subgroup)
      (A.toLinearMap.restrict hAK * compressedAction ρ hρ.1 J.openSubgroup hJ t.val.val) =
      LinearMap.trace ℂ _
        (twistedElementaryJacquetAction ρ N M hMN J.subgroup A hσN hσM hσJ t) := by
    rw [LinearMap.trace_mul_comm]
    refine trace_compressedAction_mul_twist_of_iwahoriContraction ρ hρ.1 hJ hcontr hMN hcent
      hfinJ σ hσJ hσN hσM hσNbar A.toLinearMap hA l hl hAl hAK _ ?_
    intro x
    apply Subtype.ext
    rw [fixedJacquetMap_apply, mk_compressedAction_of_iwahoriContraction ρ hρ.1 hJ hcontr hMN]
    rfl
  -- Finite coset spaces.
  let : Fintype (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup) :=
    @Fintype.ofFinite _ (finite_quotient_compactOpenLevel K J)
  let : Fintype (J.openSubgroup ⧸ conjIntersectionSubgroup J.openSubgroup t.val.val) :=
    @Fintype.ofFinite _ (finite_quotient_conjIntersectionSubgroup J.openSubgroup hJ t.val.val)
  have : Finite (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup) :=
    finite_quotient_compactOpenLevel K J
  -- Each twisted translate of the double-coset indicator has the same twisted trace.
  have hterm : ∀ q : K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup,
      twistedDistribution μ ρ hρ A.toLinearMap (leftTranslate ((q.out : K.subgroup) : G)
        (rightTranslate (σ (q.out : K.subgroup))
          (doubleCosetIndicator J.openSubgroup J.isCompact t.val.val))) =
      twistedDistribution μ ρ hρ A.toLinearMap
        (doubleCosetIndicator J.openSubgroup J.isCompact t.val.val) := by
    intro q
    have hmod : Distribution.renardModular (σ ((q.out : K.subgroup) : G)) = 1 :=
      (Distribution.RenardModular.regularity G).2.2.2 (K.subgroup.map σ.toMonoidHom)
        (by rw [Subgroup.coe_map]; exact K.isCompact.image hσ) _
        (Subgroup.mem_map_of_mem _ (q.out : K.subgroup).property)
    exact twistedDistribution_twistedTranslate μ ρ hρ σ A _ hmod _
  -- Measures of the levels.
  have hμ : (μ (K.subgroup : Set G)).toReal =
      (Fintype.card (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup) : ℝ) *
        (μ (J.openSubgroup : Set G)).toReal := by
    have h := relIndex_mul_measure μ J.subgroup K.subgroup hlev.le
      J.openSubgroup.isOpen.measurableSet
    rw [← h, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card]
    rfl
  have hμJ : ((μ (J.openSubgroup : Set G)).toReal : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact ENNReal.toReal_ne_zero.mpr ⟨J.openSubgroup.isOpen.measure_ne_zero μ
      ⟨1, J.openSubgroup.one_mem⟩, hJ.measure_lt_top.ne⟩
  have hcard : (Fintype.card (K.subgroup ⧸ J.subgroup.subgroupOf K.subgroup) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdens : elementaryTraceDensity N M hN hMN t.val =
      (Fintype.card (J.openSubgroup ⧸ conjIntersectionSubgroup J.openSubgroup t.val.val) : ℂ) := by
    rw [elementaryTraceDensity_eq_iwahoriIndex J N M Nbar hN hMN t hcontr,
      ← natCard_quotient_conjIntersectionSubgroup hcontr hMN, Nat.card_eq_fintype_card]
  rw [hlev.elementaryTest_eq_sum μ hM hσ hopen, map_smul, map_sum,
    Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    twistedDistribution_doubleCosetIndicator μ ρ hρ J.openSubgroup hJ t.val.val A.toLinearMap hAK,
    htr, hdens, hμ, smul_eq_mul]
  push_cast
  field_simp

end Langlands.Jacquet
