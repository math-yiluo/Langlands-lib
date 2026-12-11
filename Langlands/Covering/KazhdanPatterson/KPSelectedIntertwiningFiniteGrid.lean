import Langlands.Covering.KazhdanPatterson.KPIntertwiningSeparatedKernels
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.KPSelectedIntertwiningIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! # Finite grids in the selected-place intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction completionMeasurableSpace

universe u v

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => D.cocycle.Extension
local notation "E" q:max => (D.localCocycle q).Extension
local notation "L" => KTheory.placeCompletion K
local notation "p" => kpNumberFieldAdelicProjection D
local notation "W" => Equiv.Perm (Fin r)
local notation "I(" w ")" => (permutationInversions r w⁻¹)
local notation "R" => Subtype (NumberField.InfinitePlace.IsReal (K := K))
local notation "C" => Subtype (NumberField.InfinitePlace.IsComplex (K := K))
local notation "P(" S ")" => kpSelectedCoverPlaces S
local notation "X(" w ")" => ((R → I(w) → ℝ) × (C → I(w) → ℂ))
local notation "Y(" S ", " w ")" => (∀ q : S, I(w) → FiniteCompletion K q.val)
local notation "Z(" S ")" => (∀ q : S, E (Sum.inl q.val))

set_option quotPrecheck true

variable (S : Finset (FinitePlace K))

/-- The position of a finite selected place in the tuple of all selected places. -/
def kpSelectedFiniteIndex (q : S) : P(S) :=
  ⟨Sum.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩

/-- Insert finite grid entries into a tuple of selected local arguments. -/
def kpSelectedFiniteGridUpdate (z : Z(S)) (y : ∀ q : P(S), E q.val) :
    ∀ q : P(S), E q.val
  | ⟨.inl q, hq⟩ => z ⟨q, Finset.inl_mem_disjSum.mp hq⟩
  | ⟨.inr q, hq⟩ => y ⟨.inr q, hq⟩

/-- Embed a tuple of finite grid entries, padding its complement with identities. -/
def kpSelectedFiniteGridLift (z : Z(S)) : D.RestrictedLocalCovers := by
  let g : ∀ q : V, E q := fun q => match q with
    | .inl q => if h : q ∈ S then z ⟨q, h⟩ else 1
    | .inr _ => 1
  have hS := (S.map (Function.Embedding.inl : FinitePlace K ↪ V)).finite_toSet
  refine ⟨g, hS.eventually_cofinite_notMem.mono ?_⟩
  rintro (q | q) hq
  · have hq' : q ∉ S := fun h => hq (Finset.mem_map.mpr ⟨q, h, rfl⟩)
    change (if h : q ∈ S then z ⟨q, h⟩ else 1) ∈ D.liftedLevel (Sum.inl q)
    rw [dite_eq_right hq']
    exact one_mem _
  · exact one_mem _

/-- Reassemble the real and complex inversion coordinates into infinite adeles. -/
def kpSelectedArchimedeanCoordinates (w : W) (b : X(w)) : I(w) → InfiniteAdeles K :=
  fun i => (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    (fun q => b.1 q i, fun q => b.2 q i)

/-- The archimedean kernel takes the finite grid values as fixed right factors.
Its height comes only from the archimedean argument. -/
def kpSelectedArchimedeanGridKernel (f : G → ℂ) (ν : Fin r → ℂ) (w : W)
    (a x : D.RestrictedLocalCovers) (z : Z(S)) (b : X(w)) : ℂ :=
  let g := (kpArchimedeanIntertwiningArgument D hA w a x
    (kpSelectedArchimedeanCoordinates w b)).val
  borelIwasawaHeightCharacter ν (p g) * f (g * D.coverMap (kpSelectedFiniteGridLift D S z))

private theorem height_finiteGridSupport (ν : Fin r → ℂ) (z : D.RestrictedLocalCovers)
    (hz : ∀ q ∉ S.map (Function.Embedding.inl : FinitePlace K ↪ V), z q = 1) :
    borelIwasawaHeightCharacter ν (p (D.coverMap z)) =
      ∏ q : S, kpLocalHeightCharacter D ν (.inl q.val) (z (.inl q.val)) := by
  rw [borelIwasawaHeightCharacter_coverMap_eq_finprod,
    finprod_eq_prod_of_mulSupport_subset (s := S.map Function.Embedding.inl)]
  · rw [Finset.prod_map]
    exact (Finset.prod_attach S _).symm
  · intro q hq
    by_contra hqS
    exact hq (kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D q ν (hz q hqS ▸ one_mem _))

private theorem selectedPlaceAdele_fst (b : mixedEmbedding.mixedSpace K ×
    (∀ q : S, FiniteCompletion K q.val)) :
    (kpSelectedPlaceAdele S b).1 = (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm b.1 := by
  funext v
  exact kpAdeleEval_kpSelectedPlaceAdele S b
    ⟨.inr v, Finset.inr_mem_disjSum.mpr (Finset.mem_univ v)⟩

/-- A finite-grid expansion of the selected section gives a sum of products of
one joint archimedean kernel and one local kernel for each finite place. -/
def KPSelectedIntertwiningFiniteGridStatement : Prop :=
  ∀ (f : G → ℂ) (φ : (∀ q : P(S), E q.val) → ℂ) (Φ : ∀ q : V, E q → ℂ),
    (∀ q ∉ P(S), Φ q 1 = 1) →
    (∀ a : D.RestrictedLocalCovers, f (D.coverMap a) =
      φ (fun q => a q.val) * ∏ᶠ q : {q // q ∉ P(S)}, Φ q.val (a q.val)) →
    ∀ (s : Finset Z(S)) (e : ∀ q : S, E (Sum.inl q.val) → E (Sum.inl q.val) → ℂ),
      (∀ y, φ y = ∑ z ∈ s, φ (kpSelectedFiniteGridUpdate D S z y) *
        ∏ q : S, e q (z q) (y (kpSelectedFiniteIndex S q))) →
      ∀ (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers) (b : X(w) × Y(S, w)),
        kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b =
          ∑ z ∈ s, kpSelectedArchimedeanGridKernel D hA S f ν w a x z b.1 *
            ∏ q : S, kpIntertwiningLocalFactor D hA ν w a x (.inl q.val) (e q (z q))
              (fun i => (finitePlaceCompletionRingEquiv q.val).symm (b.2 q i))

set_option maxHeartbeats 850000 in
theorem kpSelectedIntertwiningFiniteGrid :
    KPSelectedIntertwiningFiniteGridStatement D hA S := by
  intro f φ Φ hΦ hf s e he ν w a x b
  let y (i : I(w)) : Adeles K :=
    kpSelectedPlaceAdele S ((fun q => b.1.1 q i, fun q => b.1.2 q i), fun q => b.2 q i)
  let z := D.restrictIn (P(S) : Set V) (a * kpIntertwiningUnipotentFamily D hA w y * x)
  let zInf := D.restrictIn (kpArchimedeanPlaces K) z
  let zf := D.restrictIn (kpArchimedeanPlaces K)ᶜ z
  let yInf := kpSelectedArchimedeanCoordinates w b.1
  have hyInf (i : I(w)) : (y i).1 = yInf i := selectedPlaceAdele_fst S _
  have hz₀ (q : V) (hq : q ∉ P(S)) : z q = 1 :=
    D.restrictIn_apply_of_notMem _ hq
  have hArg :
      D.coverMap zInf = (kpArchimedeanIntertwiningArgument D hA w a x yInf).val := by
    unfold kpArchimedeanIntertwiningArgument
    congr 1
    apply RestrictedProduct.ext
    rintro (q | q)
    · have hq : (Sum.inl q : V) ∉ kpArchimedeanPlaces K := by simp [kpArchimedeanPlaces]
      exact (D.restrictIn_apply_of_notMem _ hq).trans (D.restrictIn_apply_of_notMem _ hq).symm
    · have hq : (Sum.inr q : V) ∈ kpArchimedeanPlaces K := ⟨q, rfl⟩
      have hqP : (Sum.inr q : V) ∈ P(S) :=
        Finset.inr_mem_disjSum.mpr (Finset.mem_univ q)
      simp only [zInf, z, D.restrictIn_apply_of_mem _ hq, D.restrictIn_apply_of_mem _ hqP]
      change a (.inr q) * kpIntertwiningUnipotentFamily D hA w y (.inr q) * x (.inr q) =
        a (.inr q) * kpIntertwiningUnipotentFamily D hA w (fun i => (yInf i, 0)) (.inr q) * x (.inr q)
      rw [kpIntertwiningUnipotentFamily_apply_coordinates,
        kpIntertwiningUnipotentFamily_apply_coordinates]
      have hcoord : kpAdeleCoordinatesAt (.inr q) y =
          kpAdeleCoordinatesAt (.inr q) (fun i => (yInf i, 0)) := by
        funext i
        exact congrFun (hyInf i) q
      rw [hcoord]
  have hzfin (q : S) : zf (.inl q.val) = z (.inl q.val) :=
    D.restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])
  have hzfsupp (q : V) (hq : q ∉ S.map (Function.Embedding.inl : FinitePlace K ↪ V)) : zf q = 1 := by
    rcases q with q | q
    · have hqS : q ∉ S := fun h => hq (Finset.mem_map.mpr ⟨q, h, rfl⟩)
      exact (D.restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])).trans
        (hz₀ _ (fun h => hqS (Finset.inl_mem_disjSum.mp h)))
    · exact D.restrictIn_apply_of_notMem _ (fun h => h ⟨q, rfl⟩)
  have hH :
      borelIwasawaHeightCharacter ν (p (D.coverMap z)) =
        borelIwasawaHeightCharacter ν (p (D.coverMap zInf)) *
          ∏ q : S, kpLocalHeightCharacter D ν (.inl q.val) (z (.inl q.val)) := by
    rw [borelIwasawaHeightCharacter_projection_coverMap_eq_mul D (S := kpArchimedeanPlaces K)
      (fun q => ⟨q, rfl⟩)]
    rw [show D.restrictIn (kpArchimedeanPlaces K)ᶜ z = zf from rfl, height_finiteGridSupport D S ν zf hzfsupp]
    simp only [zInf, hzfin]
  have hgrid (t : Z(S)) :
      f (D.coverMap zInf * D.coverMap (kpSelectedFiniteGridLift D S t)) =
        φ (kpSelectedFiniteGridUpdate D S t (fun q => z q.val)) := by
    let b' := zInf * kpSelectedFiniteGridLift D S t
    have hb' (q : P(S)) : b' q.val = kpSelectedFiniteGridUpdate D S t (fun q => z q.val) q := by
      rcases q with ⟨q | q, hq⟩
      · have hqS := Finset.inl_mem_disjSum.mp hq
        have harch : (Sum.inl q : V) ∉ kpArchimedeanPlaces K := by simp [kpArchimedeanPlaces]
        change zInf (.inl q) * (if h : q ∈ S then t ⟨q, h⟩ else 1) = t ⟨q, hqS⟩
        rw [show zInf (.inl q) = 1 from D.restrictIn_apply_of_notMem _ harch,
          one_mul, dite_eq_left hqS]
      · change zInf (.inr q) * 1 = z (.inr q)
        rw [mul_one, show zInf (.inr q) = z (.inr q) from D.restrictIn_apply_of_mem _ ⟨q, rfl⟩]
    have hout (q : {q // q ∉ P(S)}) : Φ q.val (b' q.val) = 1 := by
      rcases q with ⟨q | q, hq⟩
      · have hqS : q ∉ S := fun h => hq (Finset.inl_mem_disjSum.mpr h)
        have harch : (Sum.inl q : V) ∉ kpArchimedeanPlaces K := by simp [kpArchimedeanPlaces]
        change Φ (.inl q) (zInf (.inl q) * (if h : q ∈ S then t ⟨q, h⟩ else 1)) = 1
        rw [show zInf (.inl q) = 1 from D.restrictIn_apply_of_notMem _ harch, one_mul,
          dite_eq_right hqS, hΦ _ hq]
      · exact (hq (Finset.inr_mem_disjSum.mpr (Finset.mem_univ q))).elim
    rw [← map_mul, hf b', funext hb', finprod_congr hout, finprod_one, mul_one]
  have hlocal (q : S) :
      z (.inl q.val) = a (.inl q.val) * kpLocalUpperUnipotentLift D hA (.inl q.val)
        (borelMatrixUpperUnipotent (weylInversionMatrix w
          (fun i => (finitePlaceCompletionRingEquiv q.val).symm (b.2 q i)))) * x (.inl q.val) := by
    have hq : (Sum.inl q.val : V) ∈ (P(S) : Set V) := (kpSelectedFiniteIndex S q).property
    rw [show z (.inl q.val) = _ from D.restrictIn_apply_of_mem _ hq]
    change a (.inl q.val) * kpIntertwiningUnipotentFamily D hA w y (.inl q.val) * x (.inl q.val) = _
    rw [kpIntertwiningUnipotentFamily_apply_coordinates]
    have hcoord : kpAdeleCoordinatesAt (.inl q.val) y =
        (fun i => (finitePlaceCompletionRingEquiv q.val).symm (b.2 q i)) := by
      funext i
      exact kpAdeleEval_kpSelectedPlaceAdele S _ (kpSelectedFiniteIndex S q)
    rw [hcoord]
  have hJ : kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b =
      flatBorelFamily p f ν (D.coverMap z) := by
    simp only [kpSelectedIntertwiningLocalIntegrand, kpIntertwiningSelectedFactor, z, y, map_mul,
      restrictIn_kpIntertwiningUnipotentFamily]
  have hOut : (∏ᶠ q : {q // q ∉ P(S)}, Φ q.val (z q.val)) = 1 := by
    calc
      _ = ∏ᶠ _ : {q // q ∉ P(S)}, (1 : ℂ) :=
        finprod_congr fun (q : {q // q ∉ P(S)}) => by rw [hz₀ q.val q.property, hΦ _ q.property]
      _ = 1 := finprod_one
  rw [hJ, flatBorelFamily_eq_borelIwasawaHeightCharacter, hH, hf z, hOut, mul_one,
    he (fun q => z q.val), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hKernel :
      kpSelectedArchimedeanGridKernel D hA S f ν w a x t b.1 =
        borelIwasawaHeightCharacter ν (p (D.coverMap zInf)) *
          φ (kpSelectedFiniteGridUpdate D S t (fun q => z q.val)) := by
    change borelIwasawaHeightCharacter ν
        (p (kpArchimedeanIntertwiningArgument D hA w a x yInf).val) *
      f ((kpArchimedeanIntertwiningArgument D hA w a x yInf).val *
        D.coverMap (kpSelectedFiniteGridLift D S t)) = _
    rw [← hArg, hgrid t]
  rw [hKernel]
  simp only [kpIntertwiningLocalFactor, ← hlocal, kpSelectedFiniteIndex, Finset.prod_mul_distrib]
  ac_rfl

end Langlands.KazhdanPatterson
