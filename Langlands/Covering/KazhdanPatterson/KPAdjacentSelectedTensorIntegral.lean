import Langlands.Covering.KazhdanPatterson.KPIntertwiningTailFactorization
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.KPSelectedCutCoordinates
import Langlands.Covering.KazhdanPatterson.KPSimpleRootPlaceArguments

/-! # Integration of selected tensors for a simple reflection -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Set
open NumberField (InfinitePlace mixedEmbedding)
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.GeneralLinear.PositiveSpherical
open Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open KTheory (placeCompletion)
open RestrictedProductCocycleData
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v w

variable {K : Type u} [Field K] [NumberField K]

local notation "P" S:arg => kpSelectedCoverPlaces S
local notation "I" S:arg => KPSelectedProductIndex S

/-- The selected indices in the covering-group coordinates and in the product Haar coordinates. -/
def kpSelectedCoverIndexEquiv (S : Finset (FinitePlace K)) : P S ≃ I S where
  toFun := kpSelectedCoverIndex S
  invFun
    | .inl v => ⟨.inr v, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
    | .inr v => ⟨.inl v.val, Finset.inl_mem_disjSum.mpr v.property⟩
  left_inv := by rintro ⟨v | v, hv⟩ <;> rfl
  right_inv := by rintro (v | v) <;> rfl

/-- Convert one Haar coordinate into the corresponding completion of the cover. -/
def kpSelectedCoverCoordinate (S : Finset (FinitePlace K)) (q : P S) :
    KPSelectedProductCompletion S (kpSelectedCoverIndex S q) → placeCompletion K q.val := by
  rcases q with ⟨v | v, hv⟩
  · change FiniteCompletion K v → placeCompletion K (Sum.inl v)
    exact fun t => (finitePlaceCompletionRingEquiv v).symm t
  · exact id

private theorem kpSelectedCoverCoordinate_apply (S : Finset (FinitePlace K))
    (b : ∀ q : I S, KPSelectedProductCompletion S q) (q : P S) :
    kpSelectedCoverCoordinate S q (b (kpSelectedCoverIndex S q)) = kpSelectedProductToCover S b q := by
  rcases q with ⟨v | v, hv⟩ <;> rfl

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => D.RestrictedLocalCovers
local notation "V" => (Fin r → ℂ)
local notation "R(" w ")" => permutationInversions r w⁻¹
set_option quotPrecheck false in
local notation "E₀" q:arg => (D.localCocycle q).Extension

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (q : FinitePlace K) : MeasurableSpace (FiniteCompletion K q) := borel _

/-- The integrand of a selected local factor for the simple-root intertwining integral. -/
def kpAdjacentSelectedLocalKernel (S : Finset (FinitePlace K)) (ν : V)
    (w : Equiv.Perm (Fin r)) (a x : L) (q : P S) (φ : E₀ q.val → ℂ)
    (t : KPSelectedProductCompletion S (kpSelectedCoverIndex S q)) : ℂ :=
  kpIntertwiningLocalFactor D hA ν w a x q.val φ (fun _ => kpSelectedCoverCoordinate S q t)

private theorem unipotentFamily_eval (w : Equiv.Perm (Fin r)) (q : KTheory.NumberFieldPlace K)
    (y : R(w) → Adeles K) :
    kpIntertwiningUnipotentFamily D hA w y q = kpLocalUpperUnipotentLift D hA q
      (borelMatrixUpperUnipotent (weylInversionMatrix w (kpAdeleCoordinatesAt q y))) := by
  rw [kpIntertwiningUnipotentFamily, kpUnipotentLocalFamily_apply]
  congr 1
  apply unitriangularEntryEquiv.injective
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change ((kpUpperUnipotentEval q (borelMatrixUpperUnipotent (weylInversionMatrix w y))).val :
      Matrix (Fin r) (Fin r) (placeCompletion K q)) i j =
    ((borelMatrixUpperUnipotent (weylInversionMatrix w (kpAdeleCoordinatesAt q y))).val :
      Matrix (Fin r) (Fin r) (placeCompletion K q)) i j
  rw [kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ hij, borelMatrixUpperUnipotent,
    unitriangularEntryEquiv_symm_apply_upper _ hij]
  exact (weylInversionMatrix_apply_map (kpAdeleEval q).toAddMonoidHom w y i j).symm

set_option maxHeartbeats 600000 in
private theorem selectedFactor_eq_sum_prod {ι : Type w} (s : Finset ι) (c : ι → ℂ)
    (S : Finset (FinitePlace K)) (f : E → ℂ)
    (e : ι → ∀ q : P S, E₀ q.val → ℂ) (Φ : ∀ q, E₀ q → ℂ) (hΦ : ∀ q ∉ P S, Φ q 1 = 1)
    (hf : ∀ z : L, f (D.coverMap z) =
      (∑ k ∈ s, c k * ∏ q : P S, e k q (z q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val))
    (ν : V) (w : Equiv.Perm (Fin r)) [Unique R(w)] (a x : L) (y : R(w) → Adeles K) :
    kpIntertwiningSelectedFactor D hA (P S) f ν w a x y =
      ∑ k ∈ s, c k * ∏ q : P S, kpAdjacentSelectedLocalKernel D hA S ν w a x q (e k q)
        (kpSelectedProductCoordinates S (kpSelectedPlaceCoordinates S (y default)) (kpSelectedCoverIndex S q)) := by
  let z := a * kpIntertwiningUnipotentFamily D hA w y * x
  let z₀ := D.restrictIn (P S : Set (KTheory.NumberFieldPlace K)) z
  have hz (q : P S) : z₀ q.val =
      a q.val * kpLocalUpperUnipotentLift D hA q.val
        (borelMatrixUpperUnipotent (weylInversionMatrix w (fun _ => kpAdeleEval q.val (y default)))) * x q.val := by
    rw [show z₀ q.val = z q.val from restrictIn_apply_of_mem z q.property]
    change a q.val * kpIntertwiningUnipotentFamily D hA w y q.val * x q.val = _
    have hcoords : kpAdeleCoordinatesAt q.val y =
        fun _ : R(w) => kpAdeleEval q.val (y default) := by
      funext root
      change kpAdeleEval q.val (y root) = kpAdeleEval q.val (y default)
      rw [Unique.eq_default root]
    rw [unipotentFamily_eval D hA, hcoords]
  have hheight : borelIwasawaHeightCharacter ν (p (D.coverMap z₀)) =
      ∏ q : P S, kpLocalHeightCharacter D ν q.val (z₀ q.val) := by
    have hsupp : Function.mulSupport (fun q => kpLocalEmbeddedIwasawaHeight D q ν (z₀ q)) ⊆
        (P S : Set (KTheory.NumberFieldPlace K)) := by
      intro q hq
      by_contra hn
      exact hq (kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D q ν (by
        rw [show z₀ q = 1 from restrictIn_apply_of_notMem z hn]
        exact one_mem _))
    rw [borelIwasawaHeightCharacter_coverMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ hsupp]
    exact (Finset.prod_attach (P S) _).symm
  have h1 (q : {q // q ∉ P S}) : Φ q.val (z₀ q.val) = 1 := by
    rw [show z₀ q.val = 1 from restrictIn_apply_of_notMem z q.property, hΦ _ q.property]
  have hsel : kpIntertwiningSelectedFactor D hA (P S) f ν w a x y =
      flatBorelFamily p f ν (D.coverMap z₀) := by
    unfold kpIntertwiningSelectedFactor
    simp only [z₀, z, map_mul, restrictIn_kpIntertwiningUnipotentFamily]
  rw [hsel, flatBorelFamily_eq_borelIwasawaHeightCharacter, hheight, hf]
  simp_rw [h1, finprod_one, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [kpAdjacentSelectedLocalKernel, kpSelectedCoverCoordinate_apply,
    kpSelectedProductToCover_comp, kpSelectedCoverCoordinates_adele, kpIntertwiningLocalFactor, hz q]

/-- The selected part of a separated flat section integrates to a sum of products
of its local simple-root integrals with one inverse adelic covolume. -/
def KPAdjacentSelectedTensorIntegralStatement : Prop :=
  ∀ (S : Finset (FinitePlace K)) (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
    (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  ∀ (s : Finset (∀ q : P S, E₀ q.val)) (c : (∀ q : P S, E₀ q.val) → ℂ)
    (f : E → ℂ) (e : (∀ q : P S, E₀ q.val) → ∀ q : P S, E₀ q.val → ℂ)
    (Φ : ∀ q, E₀ q → ℂ),
    (∀ q ∉ P S, Φ q 1 = 1) →
    (∀ z : L, f (D.coverMap z) =
      (∑ k ∈ s, c k * ∏ q : P S, e k q (z q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val)) →
  ∀ (ν : V) (a x : L),
    let ψ (k : ∀ q : P S, E₀ q.val) (q : P S) := kpAdjacentSelectedLocalKernel D hA S ν w a x q (e k q)
    let μS (q : P S) := kpSelectedProductHaar S μloc (kpSelectedCoverIndex S q)
    (∀ k ∈ s, ∀ q, Measurable (ψ k q) ∧ Integrable (ψ k q) (μS q)) →
    (∫ y in integralOutside R(w) S, kpIntertwiningSelectedFactor D hA (P S) f ν w a x y
        ∂(Measure.pi fun _ : R(w) => μ)) =
      (kpSelectedPlaceCovolume K : ℂ)⁻¹ * ∑ k ∈ s, c k * ∏ q : P S, ∫ t, ψ k q t ∂μS q

set_option maxHeartbeats 850000 in
theorem kpSetIntegralAdjacentSelectedTensor : KPAdjacentSelectedTensorIntegralStatement D hA := by
  intro S μ hμ μloc hhaar hμloc i j hij w s c f e Φ hΦ hf ν a x ψ μS hint
  have hi : permutationInversions r w⁻¹ = {(i, j)} := by
    rw [show w⁻¹ = w from Equiv.swap_inv i j]
    exact permutationInversions_adjacentSwap hij.symm
  let : Unique R(w) :=
    ⟨⟨⟨(i, j), hi.symm ▸ Finset.mem_singleton_self _⟩⟩, fun root => by
      apply Subtype.ext
      exact Finset.mem_singleton.mp (hi ▸ root.property)⟩
  let C := kpSelectedProductCoordinates S
  let idx := kpSelectedCoverIndexEquiv S
  let B (b : ∀ q : I S, KPSelectedProductCompletion S q) :=
    ∑ k ∈ s, c k * ∏ q : P S, ψ k q (b (idx q))
  have hB : Measurable B := by
    refine Finset.measurable_sum _ fun k hk => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun q _ => (hint k hk q).1.comp (measurable_pi_apply (idx q))
  have hprod := measurePreserving_kpSelectedProductCoordinates S μloc (fun _ => inferInstance)
  have hBC : Measurable (B ∘ C) := hB.comp hprod.measurable
  have hB_eq : ∫ b, B b ∂Measure.pi (kpSelectedProductHaar S μloc) =
      ∑ k ∈ s, c k * ∏ q : P S, ∫ t, ψ k q t ∂μS q := by
    let eπ := MeasurableEquiv.piCongrLeft (KPSelectedProductCompletion S) idx
    have heπ : MeasurePreserving eπ (Measure.pi μS) (Measure.pi (kpSelectedProductHaar S μloc)) :=
      measurePreserving_piCongrLeft (kpSelectedProductHaar S μloc) idx
    rw [← heπ.integral_comp eπ.measurableEmbedding B]
    have heval (b : ∀ q : P S, KPSelectedProductCompletion S (idx q)) (q : P S) :
        eπ b (idx q) = b q :=
      MeasurableEquiv.piCongrLeft_apply_apply idx b q
    simp only [B, heval]
    change (∫ b : ∀ q : P S, KPSelectedProductCompletion S (kpSelectedCoverIndex S q),
      ∑ k ∈ s, c k * ∏ q : P S, ψ k q (b q) ∂Measure.pi μS) = _
    let : ∀ q : P S, SigmaFinite (μS q) := fun q =>
      kpSelectedProductHaar_sigmaFinite S μloc (idx q)
    have hterm (k) (hk : k ∈ s) :
        Integrable (fun b => c k * ∏ q : P S, ψ k q (b q)) (Measure.pi μS) :=
      (Integrable.fintype_prod_dep fun q => (hint k hk q).2).const_mul _
    rw [integral_finsetSum s hterm]
    exact Finset.sum_congr rfl fun k _ => by
      rw [integral_const_mul, integral_fintype_prod_eq_prod (fun q => ψ k q)]
  calc
    _ = ∫ y in integralOutside R(w) S, (B ∘ C) (kpSelectedPlaceCoordinates S (y default))
        ∂(Measure.pi fun _ : R(w) => μ) := by
      congr 1
      funext y
      exact selectedFactor_eq_sum_prod D hA s c S f e Φ hΦ hf ν w a x y
    _ = ((kpSelectedPlaceCovolume K)⁻¹ : ℝ) *
        ∫ coords, B (C coords) ∂kpSelectedPlaceMeasure μloc := by
      have h := kpSetIntegralSelectedPlaceHaar (ι := R(w)) (G := B ∘ C) hμ μloc hμloc hBC
      have hIndex : @Unique.fintype R(w) (inferInstance : Unique R(w)) =
          Finset.Subtype.fintype R(w) := Subsingleton.elim _ _
      rw [hIndex] at h
      exact h
    _ = _ := by
      have hInteg := integral_map_of_stronglyMeasurable (μ := kpSelectedPlaceMeasure μloc)
        hprod.measurable hB.stronglyMeasurable
      rw [hprod.map_eq] at hInteg
      simpa only [Complex.ofReal_inv] using
        congrArg (((kpSelectedPlaceCovolume K : ℂ)⁻¹) * ·) (hInteg.symm.trans hB_eq)

end Langlands.KazhdanPatterson
