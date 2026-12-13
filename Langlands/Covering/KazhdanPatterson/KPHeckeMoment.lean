import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof
import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralComparisonStatement
import Langlands.Representation.Character.ProportionalSeparation

/-! # Isolating a cuspidal contribution to a Hecke moment -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Automorphic Langlands.Unramified Langlands.TraceFormula

/-- A signed comparison at a single test and spectral parameter. The additional
terms can be distinguished locally or identified by their isobaric supports. -/
def KPHeckeMoment {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (C : PositiveRankCuspidalClass K) (V : Finset (FinitePlace K)) {ι : Type}
    (a : Option ι → ℂ) : Prop :=
  let W := {v // v ∉ V}
  ∃ (J : Type) (R : W → Type) (_ : ∀ w, Semiring (R w)) (_ : ∀ w, Algebra ℂ (R w))
    (χ : Option ι ⊕ J → ∀ w, R w →ₐ[ℂ] ℂ) (b : J → ℂ),
    (∀ i w, χ (.inl i) w = χ (.inl none) w) ∧
    (∀ j, (∃ w, χ (.inr j) w ≠ χ (.inl none) w) ∨
      ∃ (D : IsobaricData K) (s : SpectralSystem (FinitePlace K) C.rank)
        (u : SpectralSystem (FinitePlace K) D.rank),
        D ≠ IsobaricData.ofCuspidal C ∧
        PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} C s ∧
        IsobaricData.HasSpectralSystem.{0, 0} D u ∧
        ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hs : v ∉ s.exceptional) (hu : v ∉ u.exceptional),
          χ (.inr j) ⟨v, hv⟩ = χ (.inl none) ⟨v, hv⟩ →
            s.eulerPolynomial v hs = u.eulerPolynomial v hu) ∧
    (∀ w (h : R w), ∃ B : ℝ, ∀ k, ‖χ k w h‖ ≤ B) ∧
    (∀ w (h : R w), ∃ h' : R w, ∀ k, χ k w h' = starRingEnd ℂ (χ k w h)) ∧
    ∀ (T : Finset W) (h : ∀ w, R w),
      HasSum (fun k => Sum.elim a b k * ∏ w ∈ T, χ k w (h w)) 0

/-- The extra terms disappear and the signed coefficients themselves sum to zero. -/
theorem KPHeckeMoment.hasSum {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {C : PositiveRankCuspidalClass K} {V : Finset (FinitePlace K)} {ι : Type}
    {a : Option ι → ℂ} (ha : KPHeckeMoment C V a) : HasSum a 0 := by
  classical
  obtain ⟨J, R, sr, alg, χ, b, heq, hj, hb, hc, h⟩ := ha
  let _ := sr
  let _ := alg
  let P (k : Option ι ⊕ J) := ∀ w, χ k w = χ (.inl none) w
  have hnot (j : J) : ¬ P (.inr j) := by
    intro H
    rcases hj j with ⟨w, hw⟩ | ⟨D, s, u, hd, hs, hu, hl⟩
    · exact hw (H w)
    apply hd
    refine HeckeIsolation.eq_ofCuspidal_of_sameEulerPolynomials
      (Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2 K) hs hu ?_
    have hv : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
    filter_upwards [hv, hl] with v hv' hl' h₁ h₂
    exact hl' hv' h₁ h₂ (H ⟨v, hv'⟩)
  have hs : Summable (Sum.elim a b) := by
    simpa only [Finset.prod_empty, mul_one] using (h ∅ (fun _ => 0)).summable
  have hz := boundedCharacterSeparation _ _ R χ (Sum.elim a b) hs hb hc h (.inl none)
  let e : Option ι ≃ {k // P k} := Equiv.ofBijective (fun i => ⟨.inl i, heq i⟩) (by
    constructor
    · exact fun _ _ h' => Sum.inl.inj (congrArg Subtype.val h')
    · rintro ⟨i | j, hi⟩
      · exact ⟨i, rfl⟩
      · exact (hnot j hi).elim)
  exact (e.hasSum_iff (f := fun k => Sum.elim a b k.val)).mpr hz

open MeasureTheory Langlands.TraceFormula.ArchimedeanUnitary Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals

/-- Compare at each value of a real label (for example a norm). The archimedean
representations are fixed, but the auxiliary Hecke data may vary with all tests. -/
def KPFixedNormHeckeComparison {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (C : PositiveRankCuspidalClass K) (V : Finset (FinitePlace K)) (ι F : Type)
    (c : F → Option ι → ℂ) : Prop :=
  ∃ (_ : MeasurableSpace (InfiniteAdelicGL K C.rank)) (_ : BorelSpace (InfiniteAdelicGL K C.rank))
    (m : Measure (InfiniteAdelicGL K C.rank)) (_ : m.IsHaarMeasure)
    (H : Option ι → Type) (_ : ∀ i, NormedAddCommGroup (H i))
    (_ : ∀ i, InnerProductSpace ℂ (H i)) (_ : ∀ i, CompleteSpace (H i))
    (σ : ∀ i, InfiniteAdelicGL K C.rank →* (H i →L[ℂ] H i))
    (A : ∀ i, SmoothCompactKernel K C.rank → (H i →L[ℂ] H i)),
    (∀ i, IsIrreducibleUnitaryRepresentation (σ i)) ∧
    (∀ i g, IsIntegratedOperator m (σ i) g (A i g)) ∧
    ∃ d : Option ι → ℝ, ∀ t : ℝ, ∀ f g,
      KPHeckeMoment C V (fun i => (if d i = t then c f i else 0) * operatorTrace (A i g))

private theorem nat_eq_zero_of_hasSum {ι : Type} (a : ι → ℕ)
    (h : HasSum (fun i => (a i : ℂ)) 0) (j : ι) : a j = 0 := by
  classical
  obtain ⟨l, hl⟩ := eventually_atTop.1 (h.eventually (Metric.ball_mem_nhds _ one_pos))
  have hb := hl (insert j l) (Finset.subset_insert _ _)
  change dist (∑ i ∈ insert j l, (a i : ℂ)) 0 < 1 at hb
  rw [← Nat.cast_sum, dist_zero_right, Complex.norm_natCast] at hb
  have hlt : ∑ i ∈ insert j l, a i < 1 := by exact_mod_cast hb
  have hle := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) (Finset.mem_insert_self j l)
  omega

set_option maxHeartbeats 1000000 in
/-- Integral positive tests force every label to agree with the label of `none`.
Thus no summation over labels is needed. -/
theorem KPFixedNormHeckeComparison.toComparison {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (FinitePlace K)} {ι F : Type} {c : F → Option ι → ℂ}
    (hc : KPFixedNormHeckeComparison C V ι F c)
    (hp : ∀ i : ι, ∃ f : F, ∃ a : ι → ℕ, a i ≠ 0 ∧ ∀ j, c f (some j) = (a j : ℂ)) :
    KPHeckeSpectralComparison K C.rank {v // v ∉ V} ι F c := by
  classical
  obtain ⟨ms, bs, m, hm, H, ng, ip, cp, σ, A, hσ, hA, d, h⟩ := hc
  let _ := ms
  let _ := bs
  let _ := hm
  let _ := ng
  let _ := ip
  let _ := cp
  have hd (k : Option ι) : d k = d none := by
    cases k with
    | none => rfl
    | some i =>
      by_contra hn
      obtain ⟨f, a, hi, ha⟩ := hp i
      let P (k : Option ι) := UnitarilyEquivalent (σ k) (σ (some i))
      let b (k : Option ι) := if d k = d (some i) then k.elim 0 a else 0
      have hb (k : Option ι) : (b k : ℂ) = if d k = d (some i) then c f k else 0 := by
        cases k <;> simp [b, Ne.symm hn, ha, apply_ite Nat.cast]
      have hz : HasSum (fun k : {k // P k} => (b k.val : ℂ)) 0 := by
        refine (archimedeanUnitaryCharacterSeparation K C.rank m (Option ι) H σ A
          (H (some i)) (σ (some i)) (A (some i)) (fun k => (b k : ℂ)) 0
          hσ hA (hσ _) (hA _) ?_).1
        intro g
        simp only [hb, zero_mul]
        exact (h (d (some i)) f g).hasSum
      have hself : P (some i) := ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
      have he := nat_eq_zero_of_hasSum (fun k : {k // P k} => b k.val) hz ⟨some i, hself⟩
      exact hi (by simpa [b] using he)
  refine ⟨ms, bs, m, hm, H, ng, ip, cp, σ, A, hσ, hA, Empty, fun _ => ℂ,
    fun _ => inferInstance, fun _ => inferInstance, fun _ _ => AlgHom.id ℂ ℂ,
    fun _ _ => Empty.elim, fun _ _ => rfl, Empty.elim, fun _ z => ⟨‖z‖, fun _ => le_rfl⟩,
    fun _ z => ⟨starRingEnd ℂ z, fun _ => rfl⟩, ?_⟩
  intro f g T u
  have hf : HasSum (fun i => c f i * operatorTrace (A i g)) 0 := by
    simpa only [hd, ite_true] using (h (d none) f g).hasSum
  apply (Equiv.sumEmpty (Option ι) Empty).symm.hasSum_iff.mp
  simpa only [zero_mul] using! hf.mul_right (∏ w ∈ T, u w)

open Langlands.HarmonicAnalysis Langlands.Character Langlands.CharacterSeparation

-- The compact open test argument of Character.ProductTraceMultiplicityOne.
private theorem integralCornerTest {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {ι : Type} {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (j : ι) (hi : (π j).IsIrreducible) :
    ∃ (f : SchwartzBruhat G) (a : ι → ℕ), a j ≠ 0 ∧
      ∀ i, distribution μ (π i) (hπ i) f = (a i : ℂ) := by
  have := nontrivial_of_isIrreducible hi
  obtain ⟨x, hx⟩ := exists_ne (0 : U j)
  obtain ⟨K, hK, hxK, -⟩ := exists_compactOpen_fixed (hπ j).1 (hπ j).1 x x
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1),
    fun i => Module.finrank ℂ (fixedVectors (π i) K.toSubgroup), ?_, fun i => ?_⟩
  · have := (hπ j).2 K
    have : Nontrivial (fixedVectors (π j) K.toSubgroup) :=
      ⟨⟨⟨x, hxK⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos.ne'
  · have := (hπ i).2 K
    rw [distribution_corner, map_one]
    exact LinearMap.trace_one ℂ _

/-- Products of local characters have integral tests detecting any selected summand. -/
theorem exists_integral_product_test {P : Type} [Fintype P]
    {G : P → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    {ι : Type} {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (i : ι) (hi : ∀ v, (π i v).IsIrreducible) :
    ∃ (f : ∀ v, SchwartzBruhat (G v)) (a : ι → ℕ), a i ≠ 0 ∧
      ∀ j, (∏ v, distribution (μ v) (π j v) (hπ j v) (f v)) = (a j : ℂ) := by
  choose f a ha he using fun v => integralCornerTest (μ v) (fun j => π j v)
    (fun j => hπ j v) i (hi v)
  refine ⟨f, fun j => ∏ v, a v j, Finset.prod_ne_zero_iff.mpr (fun v _ => ha v), ?_⟩
  intro j
  simp only [he, Nat.cast_prod]

end Langlands.KazhdanPatterson
