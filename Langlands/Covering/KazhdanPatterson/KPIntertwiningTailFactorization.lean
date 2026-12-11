import Langlands.Covering.KazhdanPatterson.KPAdelicTailIntegralProduct
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceFactorization
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof

/-! # The finite-place tail of the standard intertwining integral -/

noncomputable section

set_option autoImplicit false

open Function MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

namespace Langlands.KazhdanPatterson

universe u v

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "W" => Equiv.Perm (Fin r)
local notation "I(" w ")" => (permutationInversions r w⁻¹)

/-- The intertwining integrand with the unipotent, Weyl and evaluation-point lifts
restricted to the selected places. -/
def kpIntertwiningSelectedFactor (S : Finset V) (f : E → ℂ) (ν : Fin r → ℂ)
    (w : W) (a x : D.RestrictedLocalCovers) (y : I(w) → Adeles K) : ℂ :=
  let S₀ := (S : Set V)
  flatBorelFamily p f ν (D.coverMap (D.restrictIn S₀ a *
    kpIntertwiningUnipotentFamily D hA w (kpPlaceSetIdempotent S₀ • y) * D.restrictIn S₀ x))

/-- The local factor of the flat intertwining integrand in the local inversion coordinates. -/
def kpIntertwiningLocalFactor (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers)
    (q : V) (Φ : (D.localCocycle q).Extension → ℂ) (b : I(w) → L q) : ℂ :=
  let z := a q * kpLocalUpperUnipotentLift D hA q
    (borelMatrixUpperUnipotent (weylInversionMatrix w b)) * x q
  kpLocalHeightCharacter D ν q z * Φ z

private theorem kpIntertwiningSelectedFactor_translate (S : Finset V) (f : E → ℂ)
    (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers) (q : V) (hq : q ∉ S)
    (y : I(w) → Adeles K) (b : I(w) → L q) :
    kpIntertwiningSelectedFactor D hA S f ν w a x (y + fun i => kpAdeleSingle q (b i)) =
      kpIntertwiningSelectedFactor D hA S f ν w a x y := by
  have hzero : kpPlaceSetIdempotent (S : Set V) • (fun i => kpAdeleSingle q (b i)) = 0 := by
    funext i
    apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
    apply RestrictedProduct.ext
    intro t
    change kpAdeleEval t (kpPlaceSetIdempotent (S : Set V) * kpAdeleSingle q (b i)) =
      kpAdeleEval t ((0 : I(w) → Adeles K) i)
    rw [Pi.zero_apply, map_mul, map_zero]
    by_cases ht : t = q
    · subst t
      rw [kpAdeleEval_kpPlaceSetIdempotent_of_notMem hq, zero_mul]
    · rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne ht, mul_zero]
  simp only [kpIntertwiningSelectedFactor, smul_add, hzero, add_zero]

/-- The intertwining lift evaluates to the local unipotent lift in the local inversion coordinates. -/
theorem kpIntertwiningUnipotentFamily_apply_coordinates (w : W) (q : V)
    (y : I(w) → Adeles K) :
    kpIntertwiningUnipotentFamily D hA w y q =
      kpLocalUpperUnipotentLift D hA q
        (borelMatrixUpperUnipotent (weylInversionMatrix w (kpAdeleCoordinatesAt q y))) := by
  rw [kpIntertwiningUnipotentFamily, kpUnipotentLocalFamily_apply]
  congr 1
  apply unitriangularEntryEquiv.injective
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change ((kpUpperUnipotentEval q (borelMatrixUpperUnipotent (weylInversionMatrix w y))).val :
      Matrix (Fin r) (Fin r) (L q)) i j =
    ((borelMatrixUpperUnipotent (weylInversionMatrix w (kpAdeleCoordinatesAt q y))).val :
      Matrix (Fin r) (Fin r) (L q)) i j
  rw [kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ hij, borelMatrixUpperUnipotent,
    unitriangularEntryEquiv_symm_apply_upper _ hij]
  exact (weylInversionMatrix_apply_map (kpAdeleEval q).toAddMonoidHom w y i j).symm

private theorem kpIntertwiningLocalFactor_eq_one (S : Finset V)
    (hSt : ∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ t : NumberField.InfinitePlace K, (Sum.inr t : V) ∈ S)
    (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers)
    (q : V) (hq : q ∉ S) (ha : a q ∈ D.liftedLevel q) (hx : x q ∈ D.liftedLevel q)
    (Φ : (D.localCocycle q).Extension → ℂ) (hΦ : ∀ z ∈ D.liftedLevel q, Φ z = 1)
    (b : I(w) → L q) (hb : ∀ i, b i ∈ O q) :
    kpIntertwiningLocalFactor D hA ν w a x q Φ b = 1 := by
  let u := borelMatrixUpperUnipotent (weylInversionMatrix w b)
  have hu : u.val ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r q := by
    rw [adelicTameLinearLevel, ite_eq_left (hSt q hq),
      upperUnipotent_val_mem_integralSubgroup_iff]
    intro i j hij
    change ((borelMatrixUpperUnipotent (weylInversionMatrix w b)).val :
      Matrix (Fin r) (Fin r) (L q)) i j ∈ O q
    rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij]
    simp only [weylInversionMatrix, Matrix.of_apply]
    split_ifs with h
    · exact hb ⟨(i, j), h⟩
    · exact zero_mem _
  have hz : a q * kpLocalUpperUnipotentLift D hA q u * x q ∈ D.liftedLevel q :=
    mul_mem (mul_mem ha (kpLocalUpperUnipotentLift_mem_liftedLevel D hA q (hSt q hq) u hu)) hx
  unfold kpIntertwiningLocalFactor
  dsimp only
  rw [kpLocalHeightCharacter_eq_one_of_mem_level D hSt hSinf ν q hq hz, hΦ _ hz, mul_one]

private def kpOutsideFinitePlacesEquiv (S : Finset V)
    (hSinf : ∀ t : NumberField.InfinitePlace K, (Sum.inr t : V) ∈ S) :
    {q : FinitePlace K // q ∉ finitePlacesOf S} ≃ {q : V // q ∉ S} :=
  Equiv.ofBijective
    (fun q => ⟨Sum.inl q.1, fun h => q.2 (mem_finitePlacesOf.mpr h)⟩)
    ⟨fun _ _ h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), by
      rintro ⟨q | t, h⟩
      · exact ⟨⟨q, fun hq => h (mem_finitePlacesOf.mp hq)⟩, rfl⟩
      · exact (h (hSinf t)).elim⟩

omit [NeZero n] in
private theorem hasFiniteMulSupport_of_eq_one_on_level (S : Finset V)
    (z : D.RestrictedLocalCovers) (Φ : ∀ q, (D.localCocycle q).Extension → ℂ)
    (hΦ : ∀ q ∉ S, ∀ k ∈ D.liftedLevel q, Φ q k = 1) :
    HasFiniteMulSupport (fun q : {q // q ∉ S} => Φ q.1 (z q.1)) := by
  have hz : {q : V | z q ∉ D.liftedLevel q}.Finite := Filter.eventually_cofinite.mp z.eventually
  refine (hz.preimage Subtype.val_injective.injOn).subset ?_
  intro q hq hk
  exact hq (hΦ q.1 q.2 (z q.1) hk)

variable [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in Filter.cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- The standard intertwining integral on a factored flat family is the integral
of its selected-place factor on the unit restrictions times the convergent
product of its complementary local integrals. -/
def KPIntertwiningTailFactorizationStatement : Prop :=
  letI := D.adelicTopology
  letI : MeasurableSpace (Adeles K) := borel _
  letI : ∀ q : FinitePlace K, MeasurableSpace (L (Sum.inl q)) := fun _ => borel _
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  ∀ (μ : Measure (Adeles K)), μ.IsAddHaarMeasure →
  ∀ (μq : ∀ q : FinitePlace K, Measure (L (Sum.inl q))),
    (∀ q, IsKPPlaceHaar (Sum.inl q) (μq q)) →
  ∀ (S : Finset V), (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n) →
    (∀ t : NumberField.InfinitePlace K, (Sum.inr t : V) ∈ S) →
  ∀ (f : E → ℂ) (φ : (∀ q : S, (D.localCocycle q.1).Extension) → ℂ)
    (Φ : ∀ q, (D.localCocycle q).Extension → ℂ),
    (∀ q ∉ S, ∀ z ∈ D.liftedLevel q, Φ q z = 1) →
    (∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      φ (fun q => z q.1) * ∏ᶠ q : {q // q ∉ S}, Φ q.1 (z q.1)) →
  ∀ (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers),
    D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
    (∀ q ∉ S, a q ∈ D.liftedLevel q) → (∀ q ∉ S, x q ∈ D.liftedLevel q) →
    let μI := Measure.pi fun _ : I(w) => μ
    Integrable (borelIntertwiningIntegrand U w (flatBorelFamily p f ν) (D.coverMap x)) μI →
    ∀ R : ℂ,
    HasProd (fun q : {q : FinitePlace K // q ∉ finitePlacesOf S} =>
      ∫ b, kpIntertwiningLocalFactor D hA ν w a x (Sum.inl q.1) (Φ (Sum.inl q.1)) b
        ∂(Measure.pi fun _ : I(w) => μq q.1)) R →
    borelIntertwiningIntegral U μ w (flatBorelFamily p f ν) (D.coverMap x) =
      R * ∫ y in integralOutside I(w) (finitePlacesOf S),
        kpIntertwiningSelectedFactor D hA S f ν w a x y ∂μI

set_option maxHeartbeats 1000000 in
theorem kpIntertwiningTailFactorization :
    KPIntertwiningTailFactorizationStatement D hA hOpen hπ σ hσ := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel _
  let : ∀ q : FinitePlace K, MeasurableSpace (L (Sum.inl q)) := fun _ => borel _
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  intro μ hμ μq hμq S hSt hSinf f φ Φ hΦ hf ν w a x ha haLevel hxLevel μI hfInt R hprod
  let G := kpIntertwiningSelectedFactor D hA S f ν w a x
  let H := fun q : FinitePlace K =>
    kpIntertwiningLocalFactor D hA ν w a x (Sum.inl q) (Φ (Sum.inl q))
  have hpoint (y : I(w) → Adeles K) :
      borelIntertwiningIntegrand U w (flatBorelFamily p f ν) (D.coverMap x) y =
        G y * ∏ᶠ q : {q : FinitePlace K // q ∉ finitePlacesOf S},
          H q.1 (kpAdeleCoordinatesAt (Sum.inl q.1) y) := by
    let z := a * kpIntertwiningUnipotentFamily D hA w y * x
    have hsplit := kpIntertwiningPlaceFactorization D hA hOpen hπ σ hσ S hSinf f φ Φ
      (fun q hq => hΦ q hq 1 (one_mem _)) hf ν w a x ha y
    rw [show borelIntertwiningIntegrand U w (flatBorelFamily p f ν) (D.coverMap x) y =
        G y * (borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn (S : Set V)ᶜ z))) *
          ∏ᶠ q : {q // q ∉ S}, Φ q.1 (D.restrictIn (S : Set V)ᶜ z q.1)) by
      simpa only [G, kpIntertwiningSelectedFactor, z, map_mul,
        restrictIn_compl_kpIntertwiningUnipotentFamily, sub_smul, one_smul] using hsplit,
      kpFinitePlaceHeightProduct D S hSt hSinf ν z]
    have hres : (∏ᶠ q : {q // q ∉ S}, Φ q.1 (D.restrictIn (S : Set V)ᶜ z q.1)) =
        ∏ᶠ q : {q // q ∉ S}, Φ q.1 (z q.1) :=
      finprod_congr fun q => congrArg (Φ q.1) (RestrictedProductCocycleData.restrictIn_apply_of_mem
        z (Set.mem_compl q.2))
    rw [hres, ← finprod_mul_distrib
      (hasFiniteMulSupport_of_eq_one_on_level D S z (kpLocalHeightCharacter D ν) fun q hq _ hk =>
        kpLocalHeightCharacter_eq_one_of_mem_level D hSt hSinf ν q hq hk)
      (hasFiniteMulSupport_of_eq_one_on_level D S z Φ hΦ)]
    refine congrArg (G y * ·) ?_
    calc
      _ = ∏ᶠ q : {q // q ∉ S},
          kpIntertwiningLocalFactor D hA ν w a x q.1 (Φ q.1) (kpAdeleCoordinatesAt q.1 y) := by
        refine finprod_congr fun q => ?_
        have hz : z q.1 = a q.1 * kpLocalUpperUnipotentLift D hA q.1
            (borelMatrixUpperUnipotent (weylInversionMatrix w (kpAdeleCoordinatesAt q.1 y))) *
            x q.1 := by
          change a q.1 * kpIntertwiningUnipotentFamily D hA w y q.1 * x q.1 = _
          rw [kpIntertwiningUnipotentFamily_apply_coordinates]
        simp only [kpIntertwiningLocalFactor, hz]
      _ = _ := (finprod_comp_equiv (kpOutsideFinitePlacesEquiv S hSinf)).symm
  have hG (q : FinitePlace K) (hq : q ∉ finitePlacesOf S) (y : I(w) → Adeles K)
      (b : I(w) → L (Sum.inl q)) :
      G (y + fun i => kpAdeleSingle (Sum.inl q) (b i)) = G y :=
    kpIntertwiningSelectedFactor_translate D hA S f ν w a x (Sum.inl q)
      (fun h => hq (mem_finitePlacesOf.mpr h)) y b
  have hunit (q : FinitePlace K) (hq : q ∉ finitePlacesOf S) (b : I(w) → L (Sum.inl q))
      (hb : ∀ i, b i ∈ O (Sum.inl q)) : H q b = 1 := by
    have h : Sum.inl q ∉ S := fun h => hq (mem_finitePlacesOf.mpr h)
    exact kpIntertwiningLocalFactor_eq_one D hA S hSt hSinf ν w a x (Sum.inl q) h
      (haLevel _ h) (hxLevel _ h) (Φ _) (hΦ _ h) b hb
  have heq := funext hpoint
  rw [heq] at hfInt
  rw [borelIntertwiningIntegral, heq]
  exact kpAdelicTailIntegralProduct μ hμ μq hμq (finitePlacesOf S) G hG H hunit hfInt R hprod

end Langlands.KazhdanPatterson
