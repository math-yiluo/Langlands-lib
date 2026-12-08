import Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods

/-!
# Cosets in the covered adelic torus

The tame local centralizer calculation gives a finite bound on the cosets
supporting an induced function of finite level. Together with compactness of
the tame lifted levels it also gives a compact quotient for adelic averaging.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology KTheory Langlands.Global
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]

local notation "V" => NumberFieldPlace K

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (H : ∀ v, Subgroup (D.localCocycle v).Extension)

private theorem mul_out_mem {G : Type*} [Group G] (P : Subgroup G) (x : G) :
    x * ((QuotientGroup.mk x⁻¹ : G ⧸ P).out) ∈ P := by
  have h := QuotientGroup.eq.mp ((Quotient.out_eq' (QuotientGroup.mk x⁻¹ : G ⧸ P)).symm)
  simpa only [inv_inv] using h

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable (hdecomp : ∀ (v : FinitePlace K), Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n →
  ∀ {x : (D.localCocycle (.inl v)).Extension}, x ∈ kpLocalTorusPreimage D (.inl v) →
    (∀ y ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), Commute x y) →
      ∃ z ∈ kpLocalPowerCenterPreimage D c (.inl v),
        ∃ k ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), x = z * k)

include hdecomp in
/-- The elements of the covered torus commuting with the part of the factorizable subgroup
in a prescribed finite-level neighborhood lie in finitely many right cosets. -/
theorem kpAdelicTorus_support (hH : IsKPLocalMaximalAbelianFamily D H)
    (hP : ∀ v, kpLocalPowerCenterPreimage D c v ≤ H v)
    (U : Set (kpAdelicTorusPreimage D)) (hU : U ∈ 𝓝 (1 : kpAdelicTorusPreimage D)) :
    ∃ F : Finset (kpAdelicTorusPreimage D), ∀ x : kpAdelicTorusPreimage D,
      (∀ u ∈ U, u.val ∈ kpAdelicLocalProduct D H →
        AdelicGL.infinite K r (kpNumberFieldAdelicProjection D u) = 1 → x * u = u * x) →
      ∃ y ∈ F, ((x * y⁻¹ : kpAdelicTorusPreimage D) : D.cocycle.Extension) ∈
        kpAdelicLocalProduct D H := by
  let T := kpAdelicTorusPreimage D
  let Tv := kpLocalTorusPreimage D
  let Hv (v : V) := (H v).subgroupOf (Tv v)
  let Q (v : V) := Tv v ⧸ Hv v
  have hQ (v : V) : Finite (Q v) := by
    let Pv := (kpLocalPowerCenterPreimage D c v).subgroupOf (Tv v)
    have : Pv.FiniteIndex := finiteIndex_kpLocalPowerCenterPreimage D c v
    have hPH : Pv ≤ Hv v := fun _ hz => hP v hz
    have : (Hv v).FiniteIndex := Subgroup.finiteIndex_of_le hPH
    exact Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype (T : Set D.cocycle.Extension) (1 : T) U).mp hU
  obtain ⟨S₀, hS₀⟩ := D.exists_finset_coverMap_mem_of_mem_nhds_one hW
  let good : Set V := {v | v ∈ kpNumberFieldTamePlaces n ∧ D.liftedLevel v ⊓ Tv v ≤ H v}
  have hgood : ∀ᶠ v in cofinite, v ∈ good :=
    (eventually_kpNumberFieldTamePlaces n).and hH.2.2.2
  let B := (eventually_cofinite.mp hgood).toFinset
  let S := S₀ ∪ B
  have hS (v : V) (hv : v ∉ S) : v ∈ good := by
    by_contra hn
    exact hv (Finset.mem_union_right S₀ ((eventually_cofinite.mp hgood).mem_toFinset.mpr hn))
  let : ∀ v, Finite (Q v) := hQ
  let : Fintype (∀ v : S, Q v) := Fintype.ofFinite _
  let f (z : ∀ v : S, Q v) (v : V) : (D.localCocycle v).Extension :=
    if hv : v ∈ S then ((z ⟨v, hv⟩).out : Tv v).val⁻¹ else 1
  let rep (z : ∀ v : S, Q v) : D.RestrictedLocalCovers :=
    ⟨f z, S.eventually_cofinite_notMem.mono fun v hv => by
      simp only [f, dite_eq_right hv]
      exact Subgroup.one_mem _⟩
  have hrep (z : ∀ v : S, Q v) : D.coverMap (rep z) ∈ T := by
    apply (mem_kpAdelicTorusPreimage_iff D _).mpr
    intro v
    rw [D.coverMap_right_apply]
    change f z v ∈ Tv v
    dsimp only [f]
    split_ifs with hv
    · exact Subgroup.inv_mem _ ((z ⟨v, hv⟩).out : Tv v).property
    · exact Subgroup.one_mem _
  let y (z : ∀ v : S, Q v) : T := ⟨D.coverMap (rep z), hrep z⟩
  refine ⟨Finset.univ.image y, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := D.coverMap_surjective x.val
  have haT (v : V) : a v ∈ Tv v := by
    have h := (mem_kpAdelicTorusPreimage_iff D _).mp x.property v
    rwa [← ha, D.coverMap_right_apply] at h
  have haH (v : V) (hv : v ∉ S) : a v ∈ H v := by
    obtain hg := hS v hv
    cases v with
    | inr w => exact hg.1.elim
    | inl v =>
      have hcomm (k : (D.localCocycle (.inl v)).Extension)
          (hk : k ∈ D.liftedLevel (.inl v) ⊓ Tv (.inl v)) : Commute (a (.inl v)) k := by
        let b := RestrictedProduct.mulSingle D.liftedLevel (.inl v) k
        have hb (w : V) : b w ∈ D.liftedLevel w := by
          by_cases hw : w = .inl v
          · subst w
            rw [show b (.inl v) = k from RestrictedProduct.mulSingle_eq_same _ _ _]
            exact hk.1
          · rw [show b w = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
            exact Subgroup.one_mem _
        have hbW : D.localEmbedding (.inl v) k ∈ W := by
          apply hS₀ b hb
          intro w hw
          exact RestrictedProduct.mulSingle_eq_of_ne _ _ (by
            rintro rfl
            exact hv (Finset.mem_union_left B hw))
        have hbH := localEmbedding_mem_kpAdelicLocalProduct D H (.inl v) (hg.2 hk)
        let z : T := ⟨D.localEmbedding (.inl v) k,
          kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1 hbH⟩
        have hinf : AdelicGL.infinite K r (kpNumberFieldAdelicProjection D z) = 1 :=
          D.infinite_kpNumberFieldAdelicProjection_coverMap hb
        have hc := congrArg Subtype.val (hx z (hWU hbW) hbH hinf)
        change x.val * D.localEmbedding (.inl v) k = D.localEmbedding (.inl v) k * x.val at hc
        have he : a (.inl v) * k * (a (.inl v))⁻¹ = k := by
          apply D.localEmbedding_injective (.inl v)
          rw [← coverMap_conj_localEmbedding, ha, hc, mul_inv_cancel_right]
        exact mul_right_cancel (he.trans (mul_inv_cancel_right k (a (.inl v))).symm)
      obtain ⟨p, hp, k, hk, he⟩ := hdecomp v hg.1 (haT (.inl v)) hcomm
      rw [he]
      exact (H (.inl v)).mul_mem (hP (.inl v) hp) (hg.2 hk)
  let z (v : S) : Q v := QuotientGroup.mk ((⟨a v, haT v⟩ : Tv v)⁻¹)
  refine ⟨y z, Finset.mem_image_of_mem y (Finset.mem_univ _), ?_⟩
  change x.val * (D.coverMap (rep z))⁻¹ ∈ kpAdelicLocalProduct D H
  rw [← ha, ← map_inv, ← map_mul]
  refine ⟨a * (rep z)⁻¹, fun v => ?_, rfl⟩
  change a v * (f z v)⁻¹ ∈ H v
  by_cases hv : v ∈ S
  · simp only [f, dite_eq_left hv, inv_inv]
    exact mul_out_mem (Hv v) (⟨a v, haT v⟩ : Tv v)
  · simpa only [f, dite_eq_right hv, inv_one, mul_one] using haH v hv

include hdecomp in
/-- The quotient for averaging over the adelic factorizable torus is compact. -/
theorem compactSpace_kpStarQuotient (σ : RationalGL K r →* D.cocycle.Extension)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hH : IsKPLocalMaximalAbelianFamily D H) :
    CompactSpace (kpStarQuotient D c σ H) := by
  let T := kpLocalTorusPreimage D
  let P (v : V) := (kpLocalPowerCenterPreimage D c v).subgroupOf (H v)
  let Q (v : V) := H v ⧸ P v
  have hQ (v : V) : Finite (Q v) := by
    let PT := (kpLocalPowerCenterPreimage D c v).subgroupOf (T v)
    have : PT.FiniteIndex := finiteIndex_kpLocalPowerCenterPreimage D c v
    change Finite (H v ⧸ PT.comap ((H v).inclusion (hH.1 v)))
    infer_instance
  let R (v : V) : Set (D.localCocycle v).Extension := Set.range fun q : Q v => q.out.val⁻¹
  let good : Set V := {v | v ∈ kpNumberFieldTamePlaces n ∧
    D.liftedLevel v ⊓ T v ≤ H v ∧ IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  have hgood : ∀ᶠ v in cofinite, v ∈ good :=
    (eventually_kpNumberFieldTamePlaces n).and (hH.2.2.2.and hOpen)
  let C (v : V) : Set (D.localCocycle v).Extension :=
    if v ∈ good then ((D.liftedLevel v ⊓ T v : Subgroup _) : Set _) else R v
  have hCL : ∀ᶠ v in cofinite, C v ⊆ (D.liftedLevel v : Set (D.localCocycle v).Extension) :=
    hgood.mono fun v hv => by
      simp only [C, ite_eq_left hv]
      exact inf_le_left
  have hCH (v : V) : C v ⊆ (H v : Set (D.localCocycle v).Extension) := by
    by_cases hv : v ∈ good
    · simp only [C, ite_eq_left hv]
      exact hv.2.1
    · simp only [C, ite_eq_right hv]
      rintro _ ⟨z, rfl⟩
      exact (H v).inv_mem z.out.property
  have hC (v : V) : IsCompact (C v) := by
    by_cases hv : v ∈ good
    · simp only [C, ite_eq_left hv]
      cases v with
      | inl v => exact isCompact_kpLocalTameTorusLevel D v hv.1 (hπ _) hv.2.2
      | inr w => exact hv.1.elim
    · simp only [C, ite_eq_right hv]
      have : Finite (Q v) := hQ v
      exact (Set.finite_range _).isCompact
  let B := RestrictedProduct.coordinateBoxHomeomorph C hCL
  let ρ (z : ∀ v, C v) : kpAdelicLocalProduct D H :=
    ⟨D.coverMap (B z).val, ⟨(B z).val, fun v => hCH v (z v).property, rfl⟩⟩
  let f (z : ∀ v, C v) : kpStarQuotient D c σ H := QuotientGroup.mk (ρ z)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp
    ((D.continuous_coverMap.comp (continuous_subtype_val.comp B.continuous)).subtype_mk _)
  let : ∀ v, CompactSpace (C v) := fun v => isCompact_iff_compactSpace.mp (hC v)
  refine Function.Surjective.compactSpace hf ?_
  intro q
  refine Quotient.inductionOn' q ?_
  intro y
  obtain ⟨x, hx, hxy⟩ := y.property
  have hchoose (v : V) : ∃ k ∈ C v, x v * k⁻¹ ∈ kpLocalPowerCenterPreimage D c v ∧
      (v ∈ good → x v ∈ D.liftedLevel v → k = x v) := by
    by_cases hv : v ∈ good
    · have hxT := hH.1 v (hx v)
      simp only [C, ite_eq_left hv]
      by_cases hl : x v ∈ D.liftedLevel v
      · refine ⟨x v, ⟨hl, hxT⟩, ?_, fun _ _ => rfl⟩
        rw [mul_inv_cancel]
        exact Subgroup.one_mem _
      · cases v with
        | inr w => exact hv.1.elim
        | inl v =>
          obtain ⟨z, hz, k, hk, hzk⟩ := hdecomp v hv.1 hxT fun u hu =>
            hH.2.1 _ _ (hx _) _ (hv.2.1 hu)
          refine ⟨k, hk, ?_, fun _ h => (hl h).elim⟩
          rwa [hzk, mul_inv_cancel_right]
    · simp only [C, ite_eq_right hv]
      let a : H v := ⟨x v, hx v⟩
      let z : Q v := QuotientGroup.mk a⁻¹
      refine ⟨z.out.val⁻¹, Set.mem_range_self z, ?_, fun h => (hv h).elim⟩
      rw [inv_inv]
      exact mul_out_mem (P v) a
  choose k hk hPk hkx using hchoose
  let z : ∀ v, C v := fun v => ⟨k v, hk v⟩
  let t := (B z).val
  have hfin := eventually_cofinite.mp (hgood.and x.eventually)
  let S := hfin.toFinset
  have hzP : D.coverMap (x * t⁻¹) ∈ kpPowerCenterPreimage D c := by
    apply coverMap_mem_kpPowerCenterPreimage_of_finite_support D c S
    · exact hPk
    · intro v hv
      have hv' : v ∈ good ∧ x v ∈ D.liftedLevel v := by
        by_contra hn
        exact hv (hfin.mem_toFinset.mpr hn)
      change x v * (k v)⁻¹ = 1
      rw [hkx v hv'.1 hv'.2, mul_inv_cancel]
  refine ⟨z, QuotientGroup.eq.mpr ?_⟩
  change (D.coverMap t)⁻¹ * y.val ∈ kpRationalPowerCenterSubgroup D c σ
  have hcomm := kpAdelicLocalProduct_commute D H hH.2.1
    ((kpAdelicLocalProduct D H).inv_mem (ρ z).property) y.property
  change (D.coverMap t)⁻¹ * y.val = y.val * (D.coverMap t)⁻¹ at hcomm
  rw [hcomm, ← hxy, ← map_inv, ← map_mul]
  exact Subgroup.mem_sup_right hzP

end Langlands.KazhdanPatterson
