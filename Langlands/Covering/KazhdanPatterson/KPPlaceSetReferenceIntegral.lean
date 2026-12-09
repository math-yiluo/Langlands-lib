import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetSwap
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-!
# A reference integral that does not vanish

A continuous character `ψ` of the adeles is trivial on the adeles that vanish at the places of a
suitable finite set `T` and are integral elsewhere. For a finite set `S` of places containing the
archimedean places, with every place outside `S` tame, and for local functions `Φ v` equal to `1`
on the lifted levels outside `S`, the integral `κ` of the comparison identity
`kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul` is nonzero for a suitable choice of the
auxiliary function `a'`, provided `ψ` is trivial on the adeles vanishing on `S` and integral
outside `S`, and the family `xb` lies in the lifted levels outside `S`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Character

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The adeles whose components vanish at the places of `S` and are integral at the other
places. -/
def kpAwayIntegralZeroAdeles (S : Set V) : AddSubgroup (Adeles K) where
  carrier := {a | (∀ v ∈ S, kpAdeleEval v a = 0) ∧ ∀ v ∉ S, kpAdeleEval v a ∈ O v}
  zero_mem' := ⟨fun v _ => map_zero _, fun v _ => by
    rw [map_zero]
    exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨fun v hv => by rw [map_add, ha.1 v hv, hb.1 v hv, add_zero],
    fun v hv => by
      rw [map_add]
      exact add_mem (ha.2 v hv) (hb.2 v hv)⟩
  neg_mem' := fun ha => ⟨fun v hv => by rw [map_neg, ha.1 v hv, neg_zero],
    fun v hv => by
      rw [map_neg]
      exact neg_mem (ha.2 v hv)⟩

theorem mem_kpAwayIntegralZeroAdeles {S : Set V} {a : Adeles K} :
    a ∈ kpAwayIntegralZeroAdeles S ↔
      (∀ v ∈ S, kpAdeleEval v a = 0) ∧ ∀ v ∉ S, kpAdeleEval v a ∈ O v :=
  Iff.rfl

/-- Enlarging the set of places shrinks the subgroup. -/
theorem kpAwayIntegralZeroAdeles_anti {S T : Set V} (h : T ⊆ S) :
    kpAwayIntegralZeroAdeles S ≤ kpAwayIntegralZeroAdeles T := fun a ha =>
  ⟨fun v hv => ha.1 v (h hv), fun v hv => by
    by_cases hvS : v ∈ S
    · rw [ha.1 v hvS]
      exact zero_mem _
    · exact ha.2 v hvS⟩

/-- **A continuous character of the adeles is unramified almost everywhere.** There is a finite set
`T` of places such that `ψ` is trivial on the adeles vanishing at the places of `T` and integral
at the other places. -/
theorem exists_finset_addChar_eq_one_of_mem_kpAwayIntegralZeroAdeles
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) :
    ∃ T : Finset V, ∀ x ∈ kpAwayIntegralZeroAdeles (T : Set V), ψ x = 1 := by
  classical
  let φ : (∀ v : V, (O v : Set (E v))) → Adeles K := fun y =>
    kpNumberFieldAdeleEquiv
      (RestrictedProduct.structureMap E (fun v => (O v : Set (E v))) Filter.cofinite y)
  have hφ : Continuous φ := kpNumberFieldAdeleHomeomorph.continuous.comp
    (RestrictedProduct.isEmbedding_structureMap (R := E) (A := fun v => (O v : Set (E v)))
      (𝓕 := Filter.cofinite)).continuous
  have hφ0 : φ 0 = 0 := by
    have h : RestrictedProduct.structureMap E (fun v => (O v : Set (E v))) Filter.cofinite 0 = 0 :=
      Subtype.ext (funext fun _ => rfl)
    simp only [φ]
    rw [h, map_zero]
  have harc : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hN : (fun y => ψ (φ y)) ⁻¹' Circle.centeredArc (Real.pi / 2) ∈
      nhds (0 : ∀ v : V, (O v : Set (E v))) := by
    apply (hψ.comp hφ).continuousAt.preimage_mem_nhds
    apply (Circle.isOpen_centeredArc _).mem_nhds
    show ψ (φ 0) ∈ _
    rw [hφ0, AddChar.map_zero_eq_one]
    exact harc
  rw [nhds_pi, Filter.mem_pi] at hN
  obtain ⟨I, hI, t, ht, hsub⟩ := hN
  refine ⟨hI.toFinset, fun x hx => ?_⟩
  have key : ∀ y ∈ kpAwayIntegralZeroAdeles (hI.toFinset : Set V),
      ψ y ∈ Circle.centeredArc (Real.pi / 2) := by
    intro y hy
    let z : ∀ v : V, (O v : Set (E v)) := fun v => ⟨kpAdeleEval v y, by
      by_cases hv : v ∈ (hI.toFinset : Set V)
      · rw [hy.1 v hv]
        exact zero_mem _
      · exact hy.2 v hv⟩
    have hz : φ z = y := by
      apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
      simp only [φ]
      rw [RingEquiv.symm_apply_apply]
      exact Subtype.ext (funext fun v => rfl)
    have hzI : z ∈ I.pi t := by
      intro v hv
      have h0 : z v = 0 := Subtype.ext (hy.1 v (by simpa using hv))
      rw [h0]
      exact mem_of_mem_nhds (ht v)
    have h := hsub hzI
    simp only [Set.mem_preimage] at h
    rwa [hz] at h
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro m _
  rw [← AddChar.map_nsmul_eq_pow]
  exact key _ (AddSubgroup.nsmul_mem _ hx m)

end Character

section Box

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The finite part of an adele is integral exactly when its components at all finite places
are. -/
theorem snd_mem_integralFiniteAdeles_iff (a : Adeles K) :
    a.2 ∈ integralFiniteAdeles K ↔
      ∀ w : FinitePlace K, kpAdeleEval (Sum.inl w : V) a ∈ O (.inl w) := by
  rw [mem_integralFiniteAdeles]
  exact forall_congr' fun w => (kpAdeleEval_inl_mem_iff w a).symm

/-- The adeles with archimedean part in `U` and integral finite part. -/
def kpReferenceBox (U : Set (InfiniteAdeles K)) : Set (Adeles K) :=
  {y | y.1 ∈ U ∧ y.2 ∈ integralFiniteAdeles K}

/-- If `S` contains the archimedean places, an adele lies in the box exactly when its product with
`1_S` does and it is integral outside `S`. -/
theorem mem_kpReferenceBox_iff_smul {S : Set V}
    (hS : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) (U : Set (InfiniteAdeles K))
    (y : Adeles K) :
    y ∈ kpReferenceBox U ↔
      kpPlaceSetIdempotent S • y ∈ kpReferenceBox U ∧ y ∈ kpAwayIntegralAdeles S := by
  have h1 : (kpPlaceSetIdempotent S • y).1 = y.1 := by
    change (kpPlaceSetIdempotent S).1 * y.1 = y.1
    rw [kpPlaceSetIdempotent_fst hS, one_mul]
  have h2 : ∀ w : FinitePlace K, kpAdeleEval (Sum.inl w : V) (kpPlaceSetIdempotent S • y) =
      kpAdeleEval (Sum.inl w : V) (kpPlaceSetIdempotent S) * kpAdeleEval (Sum.inl w : V) y :=
    fun w => by rw [smul_eq_mul, map_mul]
  simp only [kpReferenceBox, Set.mem_ofPred_eq, h1, snd_mem_integralFiniteAdeles_iff,
    mem_kpAwayIntegralAdeles]
  constructor
  · rintro ⟨hU, hy⟩
    refine ⟨⟨hU, fun w => ?_⟩, fun v hv => ?_⟩
    · rw [h2]
      by_cases hw : (Sum.inl w : V) ∈ S
      · rw [kpAdeleEval_kpPlaceSetIdempotent_of_mem hw, one_mul]
        exact hy w
      · rw [kpAdeleEval_kpPlaceSetIdempotent_of_notMem hw, zero_mul]
        exact zero_mem _
    · rcases v with w | w
      · exact hy w
      · exact absurd (hS w) hv
  · rintro ⟨⟨hU, hEy⟩, hy⟩
    refine ⟨hU, fun w => ?_⟩
    by_cases hw : (Sum.inl w : V) ∈ S
    · have h := hEy w
      rwa [h2, kpAdeleEval_kpPlaceSetIdempotent_of_mem hw, one_mul] at h
    · exact hy _ hw

variable {r : ℕ}

/-- An adelic matrix whose local matrices at the finite places are integral has integral finite
part. -/
theorem finite_mem_standardIntegral_of_forall_kpAdelicGLEval (g : AdelicGL K r)
    (h : ∀ w : FinitePlace K, kpAdelicGLEval r (Sum.inl w : V) g ∈
      GeneralLinearGroup.integralSubgroup (Fin r) (O (.inl w))) :
    AdelicGL.finite K r g ∈ FiniteAdelicGL.standardIntegral K r := by
  have h' : ∀ w : FinitePlace K, (∀ i j, (g i j).2 w ∈ w.adicCompletionIntegers K) ∧
      ∀ i j, ((g⁻¹ : AdelicGL K r) i j).2 w ∈ w.adicCompletionIntegers K := by
    intro w
    have hw := h w
    rw [GeneralLinearGroup.mem_integralSubgroup, ← map_inv] at hw
    simpa only [kpAdelicGLEval_apply_val, kpAdeleEval_inl_mem_iff] using hw
  rw [FiniteAdelicGL.mem_standardIntegral]
  exact ⟨fun i j w => (h' w).1 i j, fun i j w => (h' w).2 i j⟩

end Box

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- If `S` contains the archimedean places and every place outside `S` is tame, the Borel height of
the image of the restriction to the complement of `S` of a family lying in the lifted levels
outside `S` is `1`. -/
theorem borelIwasawaHeightCharacter_coverMap_restrictIn_compl_eq_one {S : Finset V}
    (hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) (ν : Fin r → ℂ)
    (x : D.RestrictedLocalCovers) (hx : ∀ v ∉ S, x v ∈ D.liftedLevel v) :
    borelIwasawaHeightCharacter ν
      (kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn (S : Set V)ᶜ x))) = 1 := by
  apply borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact
  rw [← RestrictedProductCocycleData.restrictIn_restrictIn D (S : Set V)ᶜ x,
    projection_coverMap_restrictIn_compl D (S : Set V) (D.restrictIn (S : Set V)ᶜ x)]
  refine idempotentRestrict_mem_standardCompact_of_fst_eq_zero _ _ ?_ ?_ ?_
  · change (1 : InfiniteAdeles K) - (kpPlaceSetIdempotent (S : Set V)).1 = 0
    rw [kpPlaceSetIdempotent_fst (S := (S : Set V)) hSinf, sub_self]
  · change (1 : FiniteAdeles K) - (kpPlaceSetIdempotent (S : Set V)).2 ∈ _
    exact Subring.sub_mem _ (Subring.one_mem _) (kpPlaceSetIdempotent_snd_mem _)
  · apply finite_mem_standardIntegral_of_forall_kpAdelicGLEval
    intro w
    rw [kpAdelicGLEval_projection_coverMap]
    by_cases hw : (Sum.inl w : V) ∈ (S : Set V)
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _
        (show (Sum.inl w : V) ∉ (S : Set V)ᶜ from fun h => h hw)]
      exact Subgroup.one_mem _
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (Set.mem_compl hw)]
      have h' := ((D.mem_liftedLevel_iff _ _).mp (hx _ hw)).2
      rwa [adelicTameLinearLevel, ite_eq_left (hSt _ hw)] at h'

variable (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)

/-- **The factor outside `S` on integral coordinates.** Under the hypotheses on `S`, if `Φ v = 1`
on the lifted level at every place outside `S`, `xb` lies in the lifted levels outside `S`, and
`ψ` is trivial on the adeles vanishing on `S` and integral outside `S`, then the factor outside
`S` at `xb` and `Y - 1_S • Y` is `1` whenever the coordinates of `Y` are integral outside `S`. -/
theorem kpAwayWhittakerFactor_sub_smul_eq_one {S : Finset V}
    (hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (hΦ : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, Φ v k = 1) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (hψ : ∀ x ∈ kpAwayIntegralZeroAdeles (S : Set V), ψ x = 1)
    (xb : D.RestrictedLocalCovers) (hxb : ∀ v ∉ S, xb v ∈ D.liftedLevel v)
    (Y : W → Adeles K) (hY : ∀ q, Y q ∈ kpAwayIntegralAdeles (S : Set V)) :
    kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb
      (Y - kpPlaceSetIdempotent (S : Set V) • Y) = 1 := by
  classical
  have hy : D.restrictIn (S : Set V)ᶜ xb *
      kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent (S : Set V) • Y) =
      D.restrictIn (S : Set V)ᶜ (xb * kpWeylUnipotentFamily D hA Y) := by
    rw [map_mul, restrictIn_compl_kpWeylUnipotentFamily]
  have hlev : ∀ v ∉ S, (xb * kpWeylUnipotentFamily D hA Y) v ∈ D.liftedLevel v := by
    intro v hv
    refine mul_mem (hxb v hv) ?_
    refine kpUnipotentLocalFamily_mem_liftedLevel D hA (hSt v hv) _ fun i j hij => ?_
    rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij]
    simp only [weylInversionMatrix, Matrix.of_apply]
    split_ifs with hq
    · exact hY _ v hv
    · rw [map_zero]
      exact zero_mem _
  have hZ : ∀ q, (Y - kpPlaceSetIdempotent (S : Set V) • Y) q ∈
      kpAwayIntegralZeroAdeles (S : Set V) := by
    intro q
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        kpAdeleEval_kpPlaceSetIdempotent_of_mem hv, one_mul, sub_self]
    · rw [kpAdeleEval_sub_kpPlaceSetIdempotent_smul_of_notMem hv]
      exact hY q v hv
  have hsum : -simpleRootEntrySum (weylInversionMatrix Fin.revPerm
      (Y - kpPlaceSetIdempotent (S : Set V) • Y)) ∈ kpAwayIntegralZeroAdeles (S : Set V) := by
    refine neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_)
    split_ifs
    · simp only [weylInversionMatrix, Matrix.of_apply]
      split_ifs
      · exact hZ _
      · exact zero_mem _
    · exact zero_mem _
  rw [kpAwayWhittakerFactor, hy,
    borelIwasawaHeightCharacter_coverMap_restrictIn_compl_eq_one D hSt hSinf ν _ hlev,
    hψ _ hsum, Circle.coe_one, mul_one, mul_one]
  apply finprod_mem_of_eqOn_one
  intro v hv
  show Φ v _ = 1
  rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ hv]
  exact hΦ v hv _ (hlev v hv)

/-- **A nonvanishing reference integral.** Under the hypotheses of
`kpAwayWhittakerFactor_sub_smul_eq_one`, for an additive Haar measure `μ` there is a function `a'`
of the coordinates for which the integral `κ` of the comparison identity is nonzero. One can take
for `a'` the indicator of the set of coordinates lying in a box `U × ∏_v 𝒪_v` with `U` a relatively
compact open neighborhood of `0` in the archimedean part; then the integrand is the indicator of
the product of these boxes, whose measure is positive and finite. -/
theorem exists_kpPlaceSetSplitIntegral_ne_zero
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : letI : MeasurableSpace (Adeles K) := borel (Adeles K); μ.IsAddHaarMeasure)
    {S : Finset V} (hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (hΦ : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, Φ v k = 1) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (hψ : ∀ x ∈ kpAwayIntegralZeroAdeles (S : Set V), ψ x = 1)
    (xb : D.RestrictedLocalCovers) (hxb : ∀ v ∉ S, xb v ∈ D.liftedLevel v) :
    ∃ a' : (W → Adeles K) → ℂ,
      kpPlaceSetSplitIntegral μ (S : Set V) a'
        (Set.indicator {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
          (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)) ≠ 0 := by
  classical
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ
  obtain ⟨C, hC, hC0⟩ := exists_compact_mem_nhds (0 : InfiniteAdeles K)
  have hB : IsOpen (kpReferenceBox (K := K) (interior C)) :=
    (isOpen_interior.preimage continuous_fst).inter
      ((isOpen_integralFiniteAdeles K).preimage continuous_snd)
  have hB0 : (0 : Adeles K) ∈ kpReferenceBox (interior C) :=
    ⟨mem_interior_iff_mem_nhds.mpr hC0, zero_mem _⟩
  have hBc : kpReferenceBox (K := K) (interior C) ⊆
      C ×ˢ (integralFiniteAdeles K : Set (FiniteAdeles K)) :=
    fun y hy => ⟨interior_subset hy.1, hy.2⟩
  have hBfin : μ (kpReferenceBox (interior C)) < ⊤ :=
    (measure_mono hBc).trans_lt (hC.prod (isCompact_integralFiniteAdeles K)).measure_lt_top
  have hPm : MeasurableSet (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)) :=
    MeasurableSet.univ_pi fun _ => hB.measurableSet
  refine ⟨(Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)).indicator 1, ?_⟩
  have hint : ∀ Y : W → Adeles K,
      (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)).indicator 1
          (kpPlaceSetIdempotent (S : Set V) • Y) *
        Set.indicator {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
          (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)
          (Y - kpPlaceSetIdempotent (S : Set V) • Y) =
      (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)).indicator 1 Y := by
    intro Y
    by_cases hY : Y ∈ Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)
    · have hY' : ∀ q, Y q ∈ kpReferenceBox (interior C) := fun q => hY q (Set.mem_univ q)
      have hEY : kpPlaceSetIdempotent (S : Set V) • Y ∈
          Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C) := fun q _ =>
        ((mem_kpReferenceBox_iff_smul (S := (S : Set V)) hSinf _ _).mp (hY' q)).1
      have hYa : ∀ q, Y q ∈ kpAwayIntegralAdeles (S : Set V) := fun q =>
        ((mem_kpReferenceBox_iff_smul (S := (S : Set V)) hSinf _ _).mp (hY' q)).2
      have hG : Y - kpPlaceSetIdempotent (S : Set V) • Y ∈
          {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S} := by
        show D.coverMap (kpWeylUnipotentFamily D hA _) ∈ kpPlaceSetCover D S
        rw [coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff D hA hSt,
          coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hSt]
        exact fun v hv q => hYa q v hv
      rw [Set.indicator_of_mem hEY, Set.indicator_of_mem hG, Set.indicator_of_mem hY,
        kpAwayWhittakerFactor_sub_smul_eq_one D hA Φ hSt hSinf hΦ ν ψ hψ xb hxb Y hYa]
      simp only [Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hY]
      obtain ⟨q, hq⟩ : ∃ q, Y q ∉ kpReferenceBox (K := K) (interior C) := by
        by_contra h
        exact hY fun q _ => not_not.mp (not_exists.mp h q)
      rw [mem_kpReferenceBox_iff_smul (S := (S : Set V)) hSinf, not_and_or] at hq
      rcases hq with hq | hq
      · rw [Set.indicator_of_notMem (show kpPlaceSetIdempotent (S : Set V) • Y ∉
          Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C) from
          fun h => hq (h q (Set.mem_univ q))), zero_mul]
      · have hG : Y - kpPlaceSetIdempotent (S : Set V) • Y ∉
            {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S} := by
          intro h
          change D.coverMap (kpWeylUnipotentFamily D hA _) ∈ kpPlaceSetCover D S at h
          rw [coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff D hA hSt,
            coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hSt] at h
          exact hq fun v hv => h v hv q
        rw [Set.indicator_of_notMem hG, mul_zero]
  have hpos : 0 < (Measure.pi fun _ : W => μ)
      (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => hB).measure_pos _ ⟨0, fun _ _ => hB0⟩
  have hfin : (Measure.pi fun _ : W => μ)
      (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)) < ⊤ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => hBfin
  have hreal : (Measure.pi fun _ : W => μ).real
      (Set.univ.pi fun _ : W => kpReferenceBox (K := K) (interior C)) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hfin.ne⟩
  rw [kpPlaceSetSplitIntegral]
  simp only [hint]
  rw [integral_indicator hPm]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Complex.real_smul, mul_one, Complex.ofReal_ne_zero]
  exact hreal

end Cover

end Langlands.KazhdanPatterson
