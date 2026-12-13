import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPTwoBlockRadicalAdelicLift
import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerPeriodicity
import Langlands.Covering.KazhdanPatterson.KPCoinvariantWhittakerVanishing
import Langlands.Covering.KazhdanPatterson.KPExceptionalCentralCoinvariants
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueStatement
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Right translation by local radical elements and rank-two Whittaker coefficients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Adeles

variable {K : Type u} [Field K] [NumberField K]

/-- Multiplying an adele supported at one place `w` by an adele `a` multiplies its component by
the component of `a` at `w`. -/
theorem mul_kpAdeleSingle (a : Adeles K) (w : KTheory.NumberFieldPlace K)
    (y : KTheory.placeCompletion K w) :
    a * kpAdeleSingle w y = kpAdeleSingle w (kpAdeleEval w a * y) := by
  classical
  refine kpAdele_ext fun w' => ?_
  rw [map_mul, kpAdeleEval_kpAdeleSingle, kpAdeleEval_kpAdeleSingle]
  by_cases hw : w' = w
  · subst hw
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, mul_zero]

/-- Right multiplication version of `mul_kpAdeleSingle`. -/
theorem kpAdeleSingle_mul (a : Adeles K) (w : KTheory.NumberFieldPlace K)
    (y : KTheory.placeCompletion K w) :
    kpAdeleSingle w y * a = kpAdeleSingle w (y * kpAdeleEval w a) := by
  rw [mul_comm, mul_kpAdeleSingle, mul_comm]

/-- A continuous additive character of `𝔸_K` is trivial on the adeles supported at a finite place
`v` whose component is small enough. -/
theorem exists_pos_kpAdeleSingle_eq_one (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ δ > 0, ∀ y : (HeightOneSpectrum.adicAbv K v).Completion, ‖y‖ < δ →
      ψ (kpAdeleSingle (.inl v) y) = 1 := by
  let sv : (HeightOneSpectrum.adicAbv K v).Completion →+ Adeles K :=
    kpAdeleSingle (K := K) (.inl v)
  let ψ' : AddChar (HeightOneSpectrum.adicAbv K v).Completion ℂ :=
    { toFun := fun y => ((ψ (sv y) : Circle) : ℂ)
      map_zero_eq_one' := by
        show ((ψ (sv 0) : Circle) : ℂ) = 1
        rw [map_zero sv, AddChar.map_zero_eq_one, Circle.coe_one]
      map_add_eq_mul' := fun a b => by
        show ((ψ (sv (a + b)) : Circle) : ℂ) = ((ψ (sv a) : Circle) : ℂ) * ((ψ (sv b) : Circle) : ℂ)
        rw [map_add sv, AddChar.map_add_eq_mul, Circle.coe_mul] }
  have hc : Continuous ψ' :=
    continuous_subtype_val.comp (hψ.comp (continuous_kpAdeleSingle (K := K) (.inl v)))
  have hev := (HarmonicAnalysis.isLocallyConstant_of_continuous_addChar ψ' hc).eventually_eq 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 : ψ' y = ψ' 0 := hball (by rwa [dist_zero_right])
  rw [AddChar.map_zero_eq_one] at h1
  exact Circle.coe_eq_one.mp h1

/-- If `‖a / d‖_v ≤ c` with `c > 0`, `d d' = 1` and `‖t‖_v < M`, then `‖a t d'‖_v < c M`, for
elements of the completion of `K` at a finite place `v`. -/
theorem norm_finitePlaceCompletionRingEquiv_mul_lt (v : HeightOneSpectrum (𝓞 K))
    {a d d' t : KTheory.placeCompletion K (.inl v)} (hd : d * d' = 1) {c M : ℝ}
    (hc0 : 0 < c) (hc : ‖finitePlaceCompletionRingEquiv v (a / d)‖ ≤ c)
    (ht : ‖finitePlaceCompletionRingEquiv v t‖ < M) :
    ‖finitePlaceCompletionRingEquiv v (a * t * d')‖ < c * M := by
  let e : KTheory.placeCompletion K (.inl v) ≃+* FiniteCompletion K v :=
    finitePlaceCompletionRingEquiv v
  change ‖e (a / d)‖ ≤ c at hc
  change ‖e t‖ < M at ht
  change ‖e (a * t * d')‖ < c * M
  have hd' : e d' = (e d)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hd, map_one])
  rw [map_div₀, norm_div] at hc
  rw [map_mul, map_mul, hd', norm_mul, norm_mul, norm_inv]
  calc ‖e a‖ * ‖e t‖ * ‖e d‖⁻¹ = ‖e a‖ / ‖e d‖ * ‖e t‖ := by ring
    _ ≤ c * ‖e t‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ < c * M := mul_lt_mul_of_pos_left ht hc0

end Adeles

section FinitePlace

open GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

/-- The singleton block shape of rank two is the two-block shape `(1, 1)`. -/
theorem singletons_two_eq_twoBlock :
    BlockShape.singletons 2 = ProductLeviChamber.twoBlock 2 1 one_pos one_lt_two :=
  BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl

/-- An element of the lifted unipotent radical of the Borel subgroup of the local cover of `GL₂`
at a finite place `v` is carried by the inclusion into the adelic cover to the lift, under every
lift `L` of the adelic upper unipotent radical, of the unipotent matrix whose upper entry is an
adele supported at `v`. -/
theorem exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpBorelRadical
    (Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    {x : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension}
    (hx : x ∈ kpBorelRadical Dv (kpFinitePlace_natCast_ne_zero v)) :
    ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
      ∀ L : AdelicBlockUnipotent K 1 1 →*
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension,
        IsUnipotentLift (kpNumberFieldAdelicProjection
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
          (show 1 + 1 = 2 from rfl) L →
        WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x =
          L (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)) := by
  have hx' : x ∈ @ClosedSemidirect.Triple.U _ _ Dv.topology
      (kpParabolicTriple _ Dv (kpFinitePlace_natCast_ne_zero v)
        (ProductLeviChamber.twoBlock 2 1 one_pos one_lt_two)) := by
    unfold kpBorelRadical at hx
    rwa [singletons_two_eq_twoBlock] at hx
  obtain ⟨C, rfl⟩ := exists_kpTwoBlockRadicalLift_eq (r := 1) _ (kpFinitePlace_natCast_ne_zero v)
    one_pos one_lt_two (show 1 + 1 = 1 + 1 from rfl) Dv hx'
  refine ⟨C 0 0, fun L hL => ?_⟩
  rw [kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift (r := 1) hζ v c hc ρ hJ s hs
    (kpFinitePlace_natCast_ne_zero v) one_pos one_lt_two _ hL C]
  congr 2
  ext i j
  fin_cases i
  fin_cases j
  rfl

end FinitePlace

section Uniform

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type*} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E}

/-- **A uniform region of invariance.** Let `U` be a lift family over `p : E →* GL₂(𝔸_K)` with
central kernel killed by a positive integer, `ψ` a continuous additive character of `𝔸_K`
trivial on `K`, `v` a finite place and `T` a finite set of elements of the completion `K_v`.
There is `c > 0` such that for every `h ∈ E` with diagonal projection `P` and
`‖P₀₀,v / P₁₁,v‖_v ≤ c`, every `t ∈ T` and every `φ` left invariant under `s`, right translation
of `φ` by the lift of the unipotent matrix whose upper entry is the adele supported at `v` with
component `t` does not change the Whittaker coefficient of `φ` at `h`. -/
theorem exists_pos_borelWhittakerCoefficient_rightTranslate_single_eq
    (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    (v : HeightOneSpectrum (𝓞 K)) (T : Finset (HeightOneSpectrum.adicAbv K v).Completion) :
    ∃ c > 0, ∀ h : E, (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 →
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      ∀ t ∈ T, ∀ φ : E → ℂ, (∀ γ e, φ (s γ * e) = φ e) →
        borelWhittakerCoefficient U ψ
            (fun x => φ (x * U.lift (show 1 + 1 = 2 from rfl)
              (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))) h =
          borelWhittakerCoefficient U ψ φ h := by
  obtain ⟨δ, hδ, hψδ⟩ := exists_pos_kpAdeleSingle_eq_one ψ hψ v
  set M : ℝ := 1 + ∑ t ∈ T, ‖t‖ with hM
  have hsum : 0 ≤ ∑ t ∈ T, ‖t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM0 : 0 < M := by linarith
  have htM : ∀ t ∈ T, ‖t‖ < M := fun t ht => by
    have := Finset.single_le_sum (f := fun t => ‖t‖) (fun _ _ => norm_nonneg _) ht
    linarith
  refine ⟨δ / M, div_pos hδ hM0, fun h h01 h10 hc t ht φ hφ => ?_⟩
  refine borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq U hcent hn hker hφ ψ hψK h h01
    h10 _ ?_
  have hinv := (diagonal_mul_inv_diagonal_entries (p h) h01 h10).2
  have hmul : ∀ (a d : Adeles K) (y : KTheory.placeCompletion K (.inl v)),
      a * kpAdeleSingle (.inl v) y * d =
        kpAdeleSingle (.inl v) (kpAdeleEval (.inl v) a * y * kpAdeleEval (.inl v) d) :=
    fun a d y => by rw [mul_kpAdeleSingle, kpAdeleSingle_mul]
  refine (congrArg ψ (hmul _ _ t)).trans ?_
  apply hψδ
  have hiso : ∀ y : (HeightOneSpectrum.adicAbv K v).Completion,
      ‖finitePlaceCompletionRingEquiv v y‖ = ‖y‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero _)
  refine lt_of_eq_of_lt (hiso _).symm ?_
  have hd := (map_mul (kpAdeleEval (K := K) (.inl v)) _ _).symm.trans
    ((congrArg (kpAdeleEval (K := K) (.inl v)) hinv).trans (map_one _))
  have ht' : ‖finitePlaceCompletionRingEquiv v t‖ < M := (hiso t).symm ▸ htM t ht
  exact (norm_finitePlaceCompletionRingEquiv_mul_lt v hd (div_pos hδ hM0) hc ht').trans_eq
    (div_mul_cancel₀ δ hM0.ne')

end Uniform

section Center

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K 2}
  {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent 2 (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent 2 K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- **Central torus elements at a finite place, near the walls of the region.** Let `V` be a
genuine smooth representation of the cover of `GL₂(F_v)` whose normalized Borel Jacquet module is
isomorphic to the torus representation of `P`, and let `T` carry `V` into continuous functions on
`E`, left invariant under `s`, intertwining `V` with right translation through `j`. Suppose that
`j` carries each element of the lifted Borel radical to the lift of the unipotent matrix whose
upper entry is an adele supported at the finite place `v`. Then for every central element `z` of
the covered torus and every `x` there is `c > 0` such that
`W(T x)(h j(z)) = ω(z) δ_B^{1/2}(z) W(T x)(h)` for every `h` with diagonal projection `P` and
`‖P₀₀,v / P₁₁,v‖_v ≤ c`. -/
theorem exists_pos_borelWhittakerCoefficient_mul_center
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {N : ℕ} (hN : 0 < N)
    (hker : ∀ x, p x = 1 → x ^ N = 1) (v : HeightOneSpectrum (𝓞 K))
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {m : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 Fv) (rootsOfUnity m Fv)}
    {D : LocalSplitData (projection σ)} (hm : (m : Fv) ≠ 0)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity m Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε)
    (e : (kpNormalizedJacquet σ D hm ε (BlockShape.singletons 2)).obj V ≅ P.torusRepresentation)
    (j : σ.Extension →* E)
    (hj : ∀ a ∈ kpBorelRadical D hm, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
      j a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))
    (T : (letI := D.topology; V.obj) →ₗ[ℂ] (E → ℂ))
    (hT : letI := D.topology; ∀ g x,
      T (V.obj.representation g x) = Whittaker.rightTranslation ℂ E (j g) (T x))
    (hTs : ∀ x, T x ∈ continuousRationalInvariantFunctions s)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σ))
    (x : letI := D.topology; V.obj) :
    ∃ c > 0, ∀ h : E, (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 →
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      borelWhittakerCoefficient U ψ (T x) (h * j z.val) =
        ((P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hm z.val : ℂ)) *
          borelWhittakerCoefficient U ψ (T x) h := by
  classical
  obtain ⟨A, hAN, hA⟩ := exists_finset_borelWhittakerCoefficient_mul_center U l hc hl hlrat ψ hψ
    hψK hm V P e j T hT hTs z x
  have hj' : ∀ a : A, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
      j a.val = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)) :=
    fun a => hj a.val (hAN a.val a.property)
  choose t ht using hj'
  obtain ⟨c, hc0, hcW⟩ := exists_pos_borelWhittakerCoefficient_rightTranslate_single_eq U hcent hN
    hker ψ hψ hψK v (Finset.univ.image t)
  refine ⟨c, hc0, fun h h01 h10 hle => hA h fun a ha φ hφ => ?_⟩
  change borelWhittakerCoefficient U ψ (fun y => φ (y * j a)) h = _
  rw [show j a = j (⟨a, ha⟩ : A).val from rfl, ht ⟨a, ha⟩]
  exact hcW h h01 h10 hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) φ
    (mem_continuousRationalInvariantFunctions.mp hφ).2

end Center

end Langlands.KazhdanPatterson
