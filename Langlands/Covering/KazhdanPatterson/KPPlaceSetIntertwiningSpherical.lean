import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetIntertwiningHolomorphy
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof

/-! # Splitting the long intertwining integral at a finite place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "W" => permutationInversions (m + 1) (Fin.revPerm : Equiv.Perm (Fin (m + 1)))⁻¹
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))

/-- The long local intertwining integral of a scalar section, evaluated at the identity with
respect to the inverse of the coordinate lift of the longest permutation. -/
abbrev kpLocalLongIntertwiningAtOne (v : V) (μv : @Measure (F v) (borel (F v)))
    (φ : (D.localCocycle v).Extension → ℂ) : ℂ :=
  kpLocalLongIntertwiningIntegral D hA v μv φ 1

private theorem kpLocalJacquetIntegral_one (v : V) (μv : @Measure (F v) (borel (F v)))
    (φ : (D.localCocycle v).Extension → ℂ) :
    kpLocalJacquetIntegral D hA v μv 1 φ 1 = kpLocalLongIntertwiningAtOne D hA v μv φ := by
  simp [kpLocalJacquetIntegral, kpLocalLongIntertwiningIntegral, kpLocalLongIntertwiningAtOne]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))

omit [NeZero n] in
private theorem tame_of_notMem_places {S : Finset (Global.FinitePlace K)}
    (hS : ∀ p ∉ S, (Sum.inl p : V) ∈ kpNumberFieldTamePlaces n) :
    ∀ v ∉ places(S), v ∈ kpNumberFieldTamePlaces n := by
  intro v hv
  cases v with
  | inl p => exact hS p (fun hp => hv (Finset.inl_mem_disjSum.mpr hp))
  | inr v => exact (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ v))).elim

private theorem kpPlaceSetWhittakerIntegral_one (μ : @Measure (Adeles K) (borel (Adeles K)))
    (S : Finset (Global.FinitePlace K)) (hS : ∀ p ∉ S, (Sum.inl p : V) ∈ kpNumberFieldTamePlaces n)
    (f : D.cocycle.Extension → ℂ) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    kpPlaceSetWhittakerIntegral U μ 1 (kpPlaceSetCover D (places(S)) : Set D.cocycle.Extension)
        (fun y => f (y * g)) 1 =
      kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ S w₀ f g := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have hset : {Y : W → Adeles K | borelUnipotentLift U (weylInversionMatrix w₀ Y) ∈
      (kpPlaceSetCover D (places(S)) : Set D.cocycle.Extension)} =
        AdelicCoordinateExhaustion.integralOutside W S := by
    ext Y
    change (borelUnipotentLift U (weylInversionMatrix w₀ Y) ∈ kpPlaceSetCover D (places(S))) ↔ _
    rw [borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    change (D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D (places(S))) ↔ _
    rw [coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA (tame_of_notMem_places hS),
      AdelicCoordinateExhaustion.mem_integralOutside_iff]
    constructor
    · intro h p hp i
      exact (kpAdeleEval_inl_mem_iff p (Y i)).mp (h (.inl p) (by simpa using hp) i)
    · intro h v hv i
      cases v with
      | inl p => exact (kpAdeleEval_inl_mem_iff p (Y i)).mpr (h p (by simpa using hv) i)
      | inr v => exact (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ v))).elim
  rw [kpPlaceSetWhittakerIntegral_eq_setIntegral, kpPlaceSetIntertwiningIntegral, hset]
  simp [kpJacquetIntegrand, borelIntertwiningIntegrand]

open scoped Classical in
set_option maxHeartbeats 600000 in
/-- If the section is a normalized spherical tensor at a finite place outside `S`, enlarging `S`
by that place multiplies the restricted long intertwining integral by the local spherical integral.
The rational Weyl lift and the evaluation point are represented by families in the lifted level at
the added place, and the chosen local measure gives its integer ring volume one. -/
theorem kpPlaceSetIntertwiningIntegral_insert_eq_mul
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (p : Global.FinitePlace K) (μv : @Measure (F (.inl p)) (borel (F (.inl p))))
    (hμv : IsKPPlaceHaar (.inl p) μv) (S : Finset (Global.FinitePlace K))
    (hp : p ∉ S) (hS : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (f : D.cocycle.Extension → ℂ) (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hΦ : ∀ v ∉ places(S), ∀ k ∈ D.liftedLevel v, Φ v k = 1)
    (hRight : ∀ k ∈ D.liftedLevel (.inl p), ∀ z, Φ (.inl p) (z * k) = Φ (.inl p) z)
    (hf : ∀ y : D.RestrictedLocalCovers, f (D.coverMap y) = ∏ᶠ v, Φ v (y v))
    (x xb : D.RestrictedLocalCovers) (hx : ∀ v ∉ places(S), x v ∈ D.liftedLevel v)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹)
    (hxbL : xb (.inl p) ∈ D.liftedLevel (.inl p)) :
    kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ (insert p S) w₀ f (D.coverMap x) =
      kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ S w₀ f (D.coverMap x) *
        kpLocalLongIntertwiningAtOne D hA (.inl p) μv (Φ (.inl p)) := by
  classical
  let := D.adelicTopology
  have hpS : Sum.inl p ∉ places(S) := by simpa using hp
  have hinsert : ∀ v : V, v ∈ places(insert p S) ↔ v = Sum.inl p ∨ v ∈ places(S) := by
    intro v
    cases v <;> simp
  have hxbright : (xb (.inl p)).right = (GroupScheme.GeneralLinear.permGL (F (.inl p)) w₀)⁻¹ := by
    rw [← kpAdelicGLEval_projection_coverMap D xb (.inl p), hxb, map_inv, hσ, map_inv,
      kpAdelicGLEval_rational, GroupScheme.GeneralLinear.map_permGL]
  have hxbp := eq_inv_sectionMap_permGL_of_mem_liftedLevel D (hS p hp) _ hxbL hxbright
  let f' := fun y => f (y * D.coverMap x)
  let Φ' := fun v (g : (D.localCocycle v).Extension) => Φ v (g * x v)
  have hΦ' : ∀ v ∉ places(S), ∀ k ∈ D.liftedLevel v, Φ' v k = 1 :=
    fun v hv k hk => hΦ v hv (k * x v) (mul_mem hk (hx v hv))
  have hf' : ∀ y : D.RestrictedLocalCovers, f' (D.coverMap y) = ∏ᶠ v, Φ' v (y v) := by
    intro y
    change f (D.coverMap y * D.coverMap x) = _
    rw [← map_mul, hf]
    rfl
  have hsplit := kpPlaceSetWhittakerIntegral_insert_eq_mul D hA hOpen hπ σ hσ μ hμ p
    (hS p hp) μv hμv (1 : AddChar (Adeles K) Circle) (fun _ _ => AddChar.one_apply _)
    (tame_of_notMem_places hS) hpS hinsert f' Φ' hΦ' hf' 1 xb hxb hxbp hxbL
    (fun v _ => (D.liftedLevel v).one_mem) (fun g => by
      change Φ' (.inl p) (1 * g) = Φ' (.inl p) g
      rw [one_mul]) 1
  have hΦp : Φ' (.inl p) = Φ (.inl p) := funext (hRight _ (hx _ hpS))
  have hEmbed : D.localEmbedding (.inl p) 1 = 1 := map_one _
  have hψ : (1 : AddChar (Adeles K) Circle).compAddMonoidHom (kpAdeleSingle (.inl p)) = 1 := by
    ext
    rfl
  dsimp only [f'] at hsplit
  simp only [hEmbed, map_one, one_mul] at hsplit
  rw [hΦp, hψ, kpLocalJacquetIntegral_one,
    kpPlaceSetWhittakerIntegral_one D hA hOpen hπ σ hσ μ (insert p S)
      (fun q hq => hS q (fun h => hq (Finset.mem_insert_of_mem h))) f (D.coverMap x),
    kpPlaceSetWhittakerIntegral_one D hA hOpen hπ σ hσ μ S hS f (D.coverMap x)] at hsplit
  exact hsplit

/-- Exhausting the adelic coordinates by finite place sets multiplies the restricted long
intertwining integral by the convergent product of the local spherical integrals. -/
theorem borelIntertwiningIntegral_eq_hasProd_mul_kpPlaceSetIntertwiningIntegral
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (S : Finset (Global.FinitePlace K)) (hS : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (μv : ∀ q : Global.FinitePlace K, @Measure (F (.inl q)) (borel (F (.inl q))))
    (hμv : ∀ q, IsKPPlaceHaar (.inl q) (μv q))
    (f : D.cocycle.Extension → ℂ) (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hΦ : ∀ v ∉ places(S), ∀ k ∈ D.liftedLevel v, Φ v k = 1)
    (hRight : ∀ q ∉ S, ∀ k ∈ D.liftedLevel (.inl q), ∀ z, Φ (.inl q) (z * k) = Φ (.inl q) z)
    (hf : ∀ y : D.RestrictedLocalCovers, f (D.coverMap y) = ∏ᶠ v, Φ v (y v))
    (x xb : D.RestrictedLocalCovers) (hx : ∀ v ∉ places(S), x v ∈ D.liftedLevel v)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹)
    (hxbL : ∀ q ∉ S, xb (.inl q) ∈ D.liftedLevel (.inl q))
    (hint : letI := D.adelicTopology
      letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand U w₀ f (D.coverMap x)) (Measure.pi fun _ => μ))
    {L : ℂ} (hprod : HasProd (fun q : {q : Global.FinitePlace K // q ∉ S} =>
      kpLocalLongIntertwiningAtOne D hA (.inl q.1) (μv q.1) (Φ (.inl q.1))) L) :
    letI := D.adelicTopology
    borelIntertwiningIntegral U μ w₀ f (D.coverMap x) =
      L * kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ S w₀ f (D.coverMap x) := by
  classical
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let : BorelSpace (Adeles K) := ⟨rfl⟩
  apply AdelicCoordinateExhaustion.integral_eq_hasProd_mul_setIntegral
    (Measure.pi fun _ => μ) S hint hprod
  intro S' hSS' q hq
  have hplaces : places(S) ⊆ places(S') := by
    intro v hv
    cases v with
    | inl p => exact Finset.inl_mem_disjSum.mpr (hSS' (Finset.inl_mem_disjSum.mp hv))
    | inr v => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ v)
  rw [Finset.cons_eq_insert, mul_comm]
  exact kpPlaceSetIntertwiningIntegral_insert_eq_mul D hA hOpen hπ σ hσ μ hμ q.1 (μv q.1)
    (hμv q.1) S' hq (fun p hp => hS p (fun h => hp (hSS' h))) f Φ
    (fun v hv => hΦ v (fun h => hv (hplaces h))) (hRight q.1 q.2) hf x xb
    (fun v hv => hx v (fun h => hv (hplaces h))) hxb (hxbL q.1 q.2)

end Langlands.KazhdanPatterson
