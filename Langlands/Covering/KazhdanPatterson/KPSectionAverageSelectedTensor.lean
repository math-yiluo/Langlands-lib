import Langlands.Covering.KazhdanPatterson.KPSectionAverageFactorization
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceTensorExpansion
import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Global.RankinSelberg.TriangularDiagonal
import Langlands.Representation.Compact.CharZeroAverage

/-! # Selected-place tensors of a star average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField _root_.Topology
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.RankinSelbergGlobal.GaugeDescent
open Langlands.NormalizedIntertwining.Archimedean
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => D.cocycle.Extension
local notation "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "π" => kpNumberFieldAdelicProjection D

omit [NeZero n] in
/-- Extend a tuple in a finite set of places by the identity. -/
private def padPlaces (S : Finset V) (x : ∀ v : S, E v.val) : D.RestrictedLocalCovers :=
  ⟨fun v => if hv : v ∈ S then x ⟨v, hv⟩ else 1,
    S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by
      change v ∉ S at hv
      change (if hv : v ∈ S then x ⟨v, hv⟩ else 1) ∈ D.liftedLevel v
      rw [dite_eq_right hv]
      exact (D.liftedLevel v).one_mem⟩

omit [NeZero n] in
private theorem padPlaces_apply_mem {S : Finset V} (x : ∀ v : S, E v.val) (v : S) :
    padPlaces D S x v.val = x v :=
  dite_eq_left v.property

omit [NeZero n] in
private theorem padPlaces_apply_notMem {S : Finset V} (x : ∀ v : S, E v.val) {v : V}
    (hv : v ∉ S) : padPlaces D S x v = 1 :=
  dite_eq_right hv

omit [NeZero n] in
private theorem padPlaces_update {S : Finset V} (x : ∀ v : S, E v.val) (v : S) (y : E v.val) :
    padPlaces D S (update x v y) = D.replaceAt (padPlaces D S x) v.val y := by
  apply RestrictedProduct.ext
  intro q
  rcases eq_or_ne q v.val with h | h
  · subst q
    rw [D.replaceAt_apply_self, padPlaces_apply_mem D (update x v y) v, update_self]
  · rw [D.replaceAt_apply_of_ne _ h]
    by_cases hq : q ∈ S
    · rw [padPlaces_apply_mem D _ ⟨q, hq⟩, padPlaces_apply_mem D x ⟨q, hq⟩,
        update_of_ne (fun he => h (congrArg Subtype.val he))]
    · rw [padPlaces_apply_notMem D _ hq, padPlaces_apply_notMem D _ hq]

/-- The preimage of the standard compact at a place, tested after inclusion into the adeles. -/
def kpSelectedPlaceCompact (v : V) : Subgroup (E v) :=
  (standardCompact K r).comap ((π).comp (D.localEmbedding v))

private theorem kpAdelicGLEval_inr_eq_completionComponent
    (v : NumberField.InfinitePlace K) (g : AdelicGL K r) :
    kpAdelicGLEval r (.inr v) g = ArchimedeanPlaceModel.completionComponent v g :=
  Units.ext (Matrix.ext fun _ _ => rfl)

private theorem finite_localEmbedding_inr (v : NumberField.InfinitePlace K) (x : E (.inr v)) :
    AdelicGL.finite K r (π (D.localEmbedding (.inr v) x)) = 1 := by
  have h : π (D.localEmbedding (.inr v) x) =
      AdelicGL.ofInfinite K r (AdelicGL.infinite K r (π (D.localEmbedding (.inr v) x))) := by
    apply kpAdelicGL_ext
    intro q
    cases q with
    | inl q =>
      rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp),
        kpAdelicGLEval_ofInfinite_inl]
    | inr q =>
      rw [kpAdelicGLEval_ofInfinite_inr, kpAdelicGLEval_inr_eq_completionComponent]
      rfl
  rw [h, AdelicGL.finite_ofInfinite]

private theorem localEmbedding_mem_infiniteCompactPreimage (v : NumberField.InfinitePlace K)
    {x : E (.inr v)} (hx : x ∈ kpSelectedPlaceCompact D (.inr v)) :
    D.localEmbedding (.inr v) x ∈ infiniteCompactPreimage π := by
  have h := (mem_standardCompact_iff K r (π (D.localEmbedding (.inr v) x))).mp hx
  refine ⟨AdelicGL.infinite K r (π (D.localEmbedding (.inr v) x)), h.1, ?_⟩
  exact AdelicGL.ext_infinite_finite K r (AdelicGL.infinite_ofInfinite K r _)
    ((AdelicGL.finite_ofInfinite K r _).trans (finite_localEmbedding_inr D v x).symm)

private def kpFiniteCompactPreimage : Subgroup G :=
  ((FiniteAdelicGL.standardIntegral K r).toSubgroup.map (AdelicGL.ofFinite K r).toMonoidHom).comap π

private theorem localEmbedding_mem_finiteCompactPreimage
    (v : Global.FinitePlace K) {x : E (.inl v)}
    (hx : x ∈ kpSelectedPlaceCompact D (.inl v)) :
    D.localEmbedding (.inl v) x ∈ kpFiniteCompactPreimage D := by
  have h := (mem_standardCompact_iff K r (π (D.localEmbedding (.inl v) x))).mp hx
  refine ⟨AdelicGL.finite K r (π (D.localEmbedding (.inl v) x)), h.2, ?_⟩
  exact AdelicGL.ext_infinite_finite K r
    ((AdelicGL.infinite_ofFinite K r _).trans
      (infinite_kpNumberFieldAdelicProjection_localEmbedding D v x).symm)
    (AdelicGL.finite_ofFinite K r _)

private theorem localEmbedding_projection_mem_standardCompact_inr {L : Type} [RCLike L]
    (P : ArchimedeanPlaceModel K L) {x : E (.inr P.place)} {g : AdelicGL K r}
    (hg : g ∈ standardCompact K r) (hx : x.right = kpAdelicGLEval r (.inr P.place) g) :
    π (D.localEmbedding (.inr P.place) x) ∈ standardCompact K r := by
  have he : π (D.localEmbedding (.inr P.place) x) = P.inclusion r (P.component g) := by
    apply kpAdelicGL_ext
    intro q
    cases q with
    | inl q =>
      rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp)]
      exact (kpAdelicGLEval_ofInfinite_inl q _).symm
    | inr q =>
      rcases eq_or_ne q P.place with hq | hq
      · subst q
        rw [kpAdelicGLEval_projection_localEmbedding_self, hx]
        apply Units.ext
        ext i j
        apply P.ringEquiv.injective
        exact (congrArg (fun z : Langlands.GeneralLinear r L => z i j)
          (P.component_inclusion (P.component g))).symm
      · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hq (Sum.inr.inj h)),
          kpAdelicGLEval_inr_eq_completionComponent, P.completionComponent_inclusion_of_ne _ hq]
        rfl
  rw [he]
  apply P.inclusion_mem_standardCompact
  have h := (mem_standardInfiniteCompact_iff K r _).mp ((mem_standardCompact_iff K r g).mp hg).1
  cases P with
  | ofIsReal hv => exact h.1 ⟨_, hv⟩
  | ofIsComplex hv => exact h.2 ⟨_, hv⟩

private theorem localEmbedding_projection_mem_standardCompact (v : V)
    {x : E v} {g : AdelicGL K r} (hg : g ∈ standardCompact K r)
    (hx : x.right = kpAdelicGLEval r v g) :
    x ∈ kpSelectedPlaceCompact D v := by
  cases v with
  | inl v =>
    let S : Set V := {Sum.inl v}
    let I := kpPlaceSetIdempotent S
    have hI : I * I = I := kpPlaceSetIdempotent_mul_self S
    have hI₀ : I.1 = 0 := by
      funext w
      change kpAdeleEval (.inr w) I = 0
      exact kpAdeleEval_kpPlaceSetIdempotent_of_notMem (by simp [S])
    change π (D.localEmbedding (.inl v) x) ∈ standardCompact K r
    have he : π (D.localEmbedding (.inl v) x) = idempotentRestrict I hI g := by
      apply kpAdelicGL_ext
      intro q
      rcases eq_or_ne q (Sum.inl v : V) with hq | hq
      · subst q
        rw [kpAdelicGLEval_projection_localEmbedding_self, hx,
          kpAdelicGLEval_idempotentRestrict_of_eval_eq_one hI
            (kpAdeleEval_kpPlaceSetIdempotent_of_mem (Set.mem_singleton _))]
      · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hq,
          kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero hI
            (kpAdeleEval_kpPlaceSetIdempotent_of_notMem hq)]
    rw [he]
    exact idempotentRestrict_mem_standardCompact_of_fst_eq_zero I hI hI₀
      (kpPlaceSetIdempotent_snd_mem S) ((mem_standardCompact_iff K r g).mp hg).2
  | inr v =>
    rcases ArchimedeanPlaceModel.exists_model v with ⟨P, rfl⟩ | ⟨P, rfl⟩
    · exact localEmbedding_projection_mem_standardCompact_inr D P hg hx
    · exact localEmbedding_projection_mem_standardCompact_inr D P hg hx

private theorem exists_unipotent_mul_torus_mul_selectedCompact (hA : ∀ a : A, a ^ n = 1)
    (v : V) (x : E v) :
    ∃ u ∈ kpLocalLiftedUnipotent D hA v, ∃ t ∈ kpLocalTorusPreimage D v,
      ∃ k ∈ kpSelectedPlaceCompact D v, x = u * t * k := by
  obtain ⟨b, k, hbk, hb, hk⟩ := exists_isStandardIwasawaFactorization K r (π (D.localEmbedding v x))
  let R := KTheory.placeCompletion K v
  let b₀ : Langlands.GeneralLinear.upperTriangularSubgroup r R :=
    ⟨kpAdelicGLEval r v b, fun i j hij => by
      rw [kpAdelicGLEval_apply_val, hb hij, map_zero]⟩
  let d := GroupScheme.GeneralLinear.diagonalMatrixUnits R (triangularDiagonal r R b₀)
  let u := kpLocalUpperUnipotentLift D hA v (triangularUnipotent b₀)
  let k₀ := sectionMap (D.localCocycle v) (kpAdelicGLEval r v k)
  let t := u⁻¹ * x * k₀⁻¹
  have hx : x.right = (triangularUnipotent b₀).val * d * k₀.right := by
    rw [← kpAdelicGLEval_projection_localEmbedding_self D v x, hbk, map_mul]
    exact congrArg (· * k₀.right) (triangularUnipotent_mul_diagonal b₀).symm
  have ht : projection (D.localCocycle v) t = d := by
    change projection (D.localCocycle v) (u⁻¹ * x * k₀⁻¹) = d
    rw [map_mul, map_mul, map_inv, map_inv, projection_kpLocalUpperUnipotentLift,
      show projection (D.localCocycle v) x = x.right from rfl, hx]
    change (triangularUnipotent b₀).val⁻¹ *
      ((triangularUnipotent b₀).val * d * k₀.right) * k₀.right⁻¹ = d
    group
  refine ⟨u, ⟨_, rfl⟩, t, ⟨_, ht.symm⟩, k₀,
    localEmbedding_projection_mem_standardCompact D v hk rfl, ?_⟩
  dsimp only [t]
  group

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace G := D.adelicTopology

include hOpen in
private theorem finiteDimensional_rightSpan_of_finiteLevel {f : G → ℂ}
    (hf : HasFiniteLevel π f) (B : Subgroup G) [CompactSpace B]
    (hB : ∀ b : B, AdelicGL.infinite K r (π b) = 1) :
    FiniteDimensional ℂ (FiniteVectors.orbitSpan
      ((Whittaker.rightTranslation ℂ G).comp B.subtype) f) := by
  let := D.adelic_isTopologicalGroup hOpen
  let ρ := (Whittaker.rightTranslation ℂ G).comp B.subtype
  let : MulAction B (G → ℂ) := Langlands.Compact.CharZero.representationAction ρ
  let N := MulAction.stabilizer B f
  have hopen : IsOpen (N : Set B) := by
    apply N.isOpen_of_mem_nhds (g := 1)
    let F : Set G := {b | AdelicGL.infinite K r (π b) = 1 → ∀ x, f (x * b) = f x}
    have hF : F ∈ 𝓝 (1 : G) := hf
    have hp : (Subtype.val : B → G) ⁻¹'
        F ∈ 𝓝 (1 : B) :=
      (continuous_subtype_val : Continuous (Subtype.val : B → G)).continuousAt.preimage_mem_nhds
        (by simpa only [Subgroup.coe_one] using hF)
    filter_upwards [hp] with b hb
    exact funext (hb (hB b))
  let : Finite (B ⧸ N) := Subgroup.quotient_finite_of_isOpen N hopen
  let : Finite (MulAction.orbit B f) :=
    Finite.of_equiv (B ⧸ N) (MulAction.orbitEquivQuotientStabilizer B f).symm
  exact FiniteDimensional.span_of_finite ℂ (Set.toFinite (MulAction.orbit B f))

variable (c : ℤ) (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  (χ : kpAdelicLocalProduct D H →* ℂˣ)

local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "Q" => kpStarQuotient D c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)

private local instance : MeasurableSpace Q := borel Q

variable (μ : Measure (kpStarQuotient D c σ H)) {ω : kpPowerCenterPreimage D c →* ℂˣ}
  {hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H}

local notation "avg" => kpSectionAverage π (kpAdelicLocalProduct D H)
  (kpRationalPowerCenterSubgroup D c σ) hB χ μ

include hσ in
private theorem finiteDimensional_kpSectionAverageRightSpan
    (hH : IsKPLocalMaximalAbelianFamily D H) (hχ : IsKPStarCharacter D c σ _ hc ω χ)
    [CompactSpace Q] [IsFiniteMeasure μ]
    {f : G → ℂ} (hf : f ∈ Γ ω) (S : Finset V) (v : S) (C : Set (E v.val))
    (B : Subgroup G) (hC : ∀ k ∈ C, D.localEmbedding v.val k ∈ B)
    (hBfin : FiniteDimensional ℂ (FiniteVectors.orbitSpan
      ((Whittaker.rightTranslation ℂ G).comp B.subtype) f))
    (φ : (∀ q : S, E q.val) → ℂ) (hφ : ∀ x, avg f (D.coverMap (padPlaces D S x)) = φ x) :
    FiniteDimensional ℂ (kpSelectedPlaceRightSpan φ v C) := by
  let ρ := (Whittaker.rightTranslation ℂ G).comp B.subtype
  let W := FiniteVectors.orbitSpan ρ f
  let : FiniteDimensional ℂ W := hBfin
  have hW : W ≤ Γ ω := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf b
  let W' := W.comap (Γ ω).subtype
  let : FiniteDimensional ℂ W' :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hW).symm
  let J : (G → ℂ) →ₗ[ℂ] ((∀ q : S, E q.val) → ℂ) :=
    { toFun := fun F x => F (D.coverMap (padPlaces D S x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M := J.comp (kpSectionAverageLinear D c hOpen hπ hA σ hσ H hT χ μ hH hχ)
  apply Submodule.finiteDimensional_of_le (S₂ := W'.map M)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let b : B := ⟨D.localEmbedding v.val k, hC k k.property⟩
  refine ⟨⟨ρ b f, hW (FiniteVectors.action_mem_orbitSpan ρ b f)⟩,
    FiniteVectors.action_mem_orbitSpan ρ b f, ?_⟩
  funext x
  change avg (fun g => f (g * D.localEmbedding v.val k)) (D.coverMap (padPlaces D S x)) =
    φ (update x v (x v * k.val))
  rw [kpSectionAverage_comp_mul_right, ← hφ, padPlaces_update,
    ← D.coverMap_replaceAt_mul_localEmbedding, ← padPlaces_update, update_eq_self]

include hOpen hπ in
private theorem compactSpace_kpFiniteCompactPreimage [Finite A] :
    CompactSpace (kpFiniteCompactPreimage D) := by
  apply isCompact_iff_compactSpace.mp
  exact (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
    ((FiniteAdelicGL.isCompact_standardIntegral K r).image (AdelicGL.ofFinite K r).continuous)

omit [∀ v, IsTopologicalGroup (E v)] in
private theorem kpSectionAverage_padPlaces {f : G → ℂ} {S : Finset V}
    {φ : (∀ q : S, E q.val) → ℂ} {Φ : ∀ q, E q → ℂ}
    (hΦ : ∀ q ∉ S, Φ q 1 = 1)
    (hφ : ∀ z : D.RestrictedLocalCovers,
      avg f (D.coverMap z) =
        φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val))
    (y : ∀ q : S, E q.val) : avg f (D.coverMap (padPlaces D S y)) = φ y := by
  rw [hφ, show (fun q : S => padPlaces D S y q.val) = y from
    funext (padPlaces_apply_mem D y)]
  rw [finprod_congr (fun q => by rw [padPlaces_apply_notMem D y q.property, hΦ q.val q.property]),
    finprod_one, mul_one]

include hOpen hπ hσ in
private theorem finiteDimensional_kpSectionAverageSliceSpan [Finite A] [CompactSpace Q]
    [IsFiniteMeasure μ] [SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ]
    (hH : IsKPLocalMaximalAbelianFamily D H) (hχ : IsKPStarCharacter D c σ _ hc ω χ)
    {f : G → ℂ} (hf : f ∈ Γ ω) (S : Finset V) (q : S)
    (hfinite : ∀ v : NumberField.InfinitePlace K, q.val = .inr v → IsInfiniteCompactFinite π f)
    (φ : (∀ q : S, E q.val) → ℂ) (hφ : ∀ y, avg f (D.coverMap (padPlaces D S y)) = φ y) :
    FiniteDimensional ℂ (kpSelectedPlaceSliceSpan φ q) := by
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hlaw := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT χ μ hH hχ hf
  let P : Set (E q.val) :=
    Set.range fun p : (kpLocalLiftedUnipotent D hA q.val) × H q.val => p.1.val * p.2.val
  let C : Set (E q.val) := kpSelectedPlaceCompact D q.val
  let η (p : P) : ℂ :=
    kpSectionFactor π (kpAdelicLocalProduct D H) hB χ
      ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H q.val (Classical.choose p.property).2.property⟩
  let T := kpLocalTorusPreimage D q.val
  let L := Quotient (QuotientGroup.rightRel ((H q.val).subgroupOf T))
  let : Finite L := finite_kpLocalTorusCosets D hH hA q.val
  let : Fintype L := Fintype.ofFinite L
  let R : Finset (E q.val) := Finset.univ.image fun a : L => (Quotient.out a : T).val
  let : FiniteDimensional ℂ (kpSelectedPlaceRightSpan φ q C) := by
    rcases q with ⟨v | v, hv⟩
    · let B := kpFiniteCompactPreimage D
      let : CompactSpace B := compactSpace_kpFiniteCompactPreimage D hOpen hπ
      have hBfinite (k : B) : AdelicGL.infinite K r (π k) = 1 := by
        obtain ⟨_, _, hk⟩ := k.property
        rw [← hk]
        exact AdelicGL.infinite_ofFinite K r _
      exact finiteDimensional_kpSectionAverageRightSpan D hOpen hπ c hA σ hσ H hT χ μ hH hχ
        hf S ⟨.inl v, hv⟩ _ B (fun _ hk => localEmbedding_mem_finiteCompactPreimage D v hk)
        (finiteDimensional_rightSpan_of_finiteLevel D hOpen hf.1.2.2.1 B hBfinite) φ hφ
    · exact finiteDimensional_kpSectionAverageRightSpan D hOpen hπ c hA σ hσ H hT χ μ hH hχ
        hf S ⟨.inr v, hv⟩ _ (infiniteCompactPreimage π)
        (fun _ hk => localEmbedding_mem_infiniteCompactPreimage D v hk) (hfinite v rfl) φ hφ
  apply finiteDimensional_kpSelectedPlaceSliceSpan φ q P C η R
  · intro x
    obtain ⟨u, hu, t, ht, k, hk, hx⟩ := exists_unipotent_mul_torus_mul_selectedCompact D hA q.val x
    let c₀ : L := Quotient.mk'' (⟨t, ht⟩ : T)
    let a : E q.val := (Quotient.out c₀ : T).val
    have hta : t * a⁻¹ ∈ H q.val := rightRel_subgroupOf_mul_inv_out_mem (⟨t, ht⟩ : T)
    have ha : a ∈ R := Finset.mem_image.mpr ⟨c₀, Finset.mem_univ _, rfl⟩
    refine ⟨⟨u * (t * a⁻¹), ⟨(⟨u, hu⟩, ⟨t * a⁻¹, hta⟩), rfl⟩⟩, ⟨a, ha⟩, ⟨k, hk⟩, ?_⟩
    change x = u * (t * a⁻¹) * a * k
    rw [hx]
    group
  · intro p y x
    rw [← hφ (update y q (p.val * x)), ← hφ (update y q x),
      padPlaces_update, padPlaces_update, ← D.localEmbedding_mul_coverMap_replaceAt]
    let uh := Classical.choose p.property
    have hp : uh.1.val * uh.2.val = p.val := Classical.choose_spec p.property
    rw [← hp, map_mul, mul_assoc]
    rw [apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift U.isUnipotentLift
      hlaw.2 q.val uh.1.property]
    exact hlaw.1 ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H q.val uh.2.property⟩ _

/-- A compact-finite Eisenstein section's selected factor in a star average is a finite
sum of products of functions in the corresponding one-place slice spans. -/
def KPSectionAverageSelectedTensorStatement : Prop :=
  Finite A → CompactSpace Q → IsFiniteMeasure μ → SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ →
  IsKPLocalMaximalAbelianFamily D H →
  ∀ (hcH : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPStarCharacter D c σ _ hcH ω χ →
  ∀ f ∈ Γ ω, IsInfiniteCompactFinite π f →
    ∀ (S : Finset V) (φ : (∀ q : S, E q.val) → ℂ) (Φ : ∀ q, E q → ℂ),
      (∀ q ∉ S, Φ q 1 = 1) →
      (∀ z : D.RestrictedLocalCovers,
        avg f (D.coverMap z) = φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
      ∃ (s : Finset (∀ q : S, E q.val)) (e : ∀ q : S, E q.val → E q.val → ℂ),
        (∀ q y, e q y ∈ kpSelectedPlaceSliceSpan φ q) ∧
        ∀ y, φ y = ∑ z ∈ s, φ z * ∏ q, e q (z q) (y q)

set_option maxHeartbeats 800000 in
theorem kpSectionAverageSelectedTensor :
    KPSectionAverageSelectedTensorStatement D hOpen hπ c hA σ hσ H hT χ μ := by
  intro hAfinite hQ hμ hμinv hH hcH ω hχ f hf hfcompact S φ Φ hΦ hφ
  let : Finite A := hAfinite
  let : CompactSpace Q := hQ
  let : IsFiniteMeasure μ := hμ
  let : SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ := hμinv
  let (q : S) : FiniteDimensional ℂ (kpSelectedPlaceSliceSpan φ q) :=
    finiteDimensional_kpSectionAverageSliceSpan D hOpen hπ c hA σ hσ H hT χ μ hH hχ hf S q
      (fun _ _ => hfcompact) φ (kpSectionAverage_padPlaces D c σ H hT χ μ hΦ hφ)
  exact exists_grid_interpolation (kpSelectedPlaceSliceSpan φ) φ (mem_kpSelectedPlaceSliceSpan φ)

/-- The finite selected coordinates of a star average admit simultaneous
interpolation with all the other coordinates kept as parameters. -/
def KPSectionAverageFinitePlaceTensorStatement : Prop :=
  Finite A → CompactSpace Q → IsFiniteMeasure μ → SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ →
  IsKPLocalMaximalAbelianFamily D H →
  ∀ (hcH : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPStarCharacter D c σ _ hcH ω χ →
  ∀ f ∈ Γ ω, ∀ (S T : Finset V) (hTS : T ⊆ S),
    (∀ q ∈ T, ∃ v : Global.FinitePlace K, q = .inl v) →
    ∀ (φ : (∀ q : S, E q.val) → ℂ) (Φ : ∀ q, E q → ℂ),
      (∀ q ∉ S, Φ q 1 = 1) →
      (∀ z : D.RestrictedLocalCovers,
        avg f (D.coverMap z) = φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
      ∃ (s : Finset (∀ q : T, E q.val)) (e : ∀ q : T, E q.val → E q.val → ℂ),
        (∀ q x, e q x ∈ kpSelectedPlaceSliceSpan φ ⟨q.val, hTS q.property⟩) ∧
        ∀ y, φ y = ∑ z ∈ s,
          φ (fun q => if h : q.val ∈ T then z ⟨q.val, h⟩ else y q) *
            ∏ q : T, e q (z q) (y ⟨q.val, hTS q.property⟩)

set_option maxHeartbeats 800000 in
theorem kpSectionAverageFinitePlaceTensor :
    KPSectionAverageFinitePlaceTensorStatement D hOpen hπ c hA σ hσ H hT χ μ := by
  intro hAfinite hQ hμ hμinv hH hcH ω hχ f hf S T hTS hTfinite φ Φ hΦ hφ
  let : Finite A := hAfinite
  let : CompactSpace Q := hQ
  let : IsFiniteMeasure μ := hμ
  let : SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ := hμinv
  let i (q : T) : S := ⟨q.val, hTS q.property⟩
  let W (q : T) := kpSelectedPlaceSliceSpan φ (i q)
  let (q : T) : FiniteDimensional ℂ (W q) :=
    finiteDimensional_kpSectionAverageSliceSpan D hOpen hπ c hA σ hσ H hT χ μ hH hχ hf S (i q)
      (fun v hv => by
        obtain ⟨v', hv'⟩ := hTfinite q.val q.property
        exact (Sum.inl_ne_inr (hv'.symm.trans hv)).elim) φ
      (kpSectionAverage_padPlaces D c σ H hT χ μ hΦ hφ)
  choose R e he hint using fun q : T => exists_finset_interpolation (W q)
  refine ⟨Fintype.piFinset R, e, he, fun y => ?_⟩
  let b (z : ∀ q : T, E q.val) (q : S) : E q.val :=
    if h : q.val ∈ T then z ⟨q.val, h⟩ else y q
  have hupdate (q : T) (z : ∀ v : T, E v.val) (x : E q.val) :
      b (update z q x) = update (b z) (i q) x := by
    funext v
    by_cases hv : v = i q
    · subst v
      simp [b, i, q.property]
    · have hval : v.val ≠ q.val := fun h => hv (Subtype.ext h)
      rw [update_of_ne hv]
      by_cases h : v.val ∈ T
      · simp [b, h, update_of_ne (show (⟨v.val, h⟩ : T) ≠ q from
          fun heq => hval (congrArg Subtype.val heq))]
      · simp [b, h]
  have hφy (q : T) (z : ∀ v : T, E v.val) :
      (fun x => φ (b (update z q x))) ∈ W q := by
    simp_rw [hupdate]
    exact mem_kpSelectedPlaceSliceSpan φ (i q) (b z)
  have hb : b (fun q => y (i q)) = y := by
    funext q
    by_cases h : q.val ∈ T <;> simp [b, i, h]
  change φ y = ∑ z ∈ Fintype.piFinset R, φ (b z) * ∏ q : T, e q (z q) (y (i q))
  simpa only [hb] using
    grid_interpolation W R e hint (fun z => φ (b z)) hφy (fun q => y (i q))

end Langlands.KazhdanPatterson
