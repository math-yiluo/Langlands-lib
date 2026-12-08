import Langlands.Covering.GenuineBorelSimpleRootLift
import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding

/-!
# Factoring the Jacquet integrand along a set of places

On the number field cover, write the unipotent variable of the Jacquet integrand through its
coordinates `Y` at the positions of the longest permutation, and split `Y` along the idempotent
adele `1_S` of a finite set `S` of places containing the archimedean places:
`Y = 1_S • Y + (Y - 1_S • Y)`. For an induced pure tensor `f(D.coverMap x) = ∏ᶠ v, F v (x v)` such
that, for every place `v` outside `S`, the factor `F v` equals `1` on `D.liftedLevel v` and agrees
with a given function `Φ v`, the value of the flat family `f_ν` times the
character `ψ̄` at the image of `a · x_Y` (`x_Y` the family of local unipotent lifts) is the product
of the same expression for the restriction of `a` to `S` at `1_S • Y` and of a factor
`kpAwayWhittakerFactor` depending only on the restriction of `a` to the complement of `S`, on
`Φ` and on `Y - 1_S • Y`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Coordinates

variable {r : ℕ}

/-- The entry of the Weyl inversion matrix at an inversion position is the coordinate there. -/
theorem weylInversionMatrix_apply_coe {R : Type*} [Zero R] (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) (q : permutationInversions r w⁻¹) :
    weylInversionMatrix w Y q.1.1 q.1.2 = Y q := by
  simp [weylInversionMatrix, q.2]

/-- The sum of the entries just above the diagonal is additive. -/
theorem simpleRootEntrySum_add {R : Type*} [AddCommMonoid R] (X₁ X₂ : Matrix (Fin r) (Fin r) R) :
    simpleRootEntrySum (X₁ + X₂) = simpleRootEntrySum X₁ + simpleRootEntrySum X₂ := by
  unfold simpleRootEntrySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Matrix.add_apply]

end Coordinates

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- The family of the canonical local lifts of the upper unitriangular matrix with coordinates `Y`
at the positions of the longest permutation. -/
def kpWeylUnipotentFamily (Y : W → Adeles K) : D.RestrictedLocalCovers :=
  kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent (weylInversionMatrix Fin.revPerm Y))

/-- The restriction to `S` of the family of `Y` is the family of `1_S • Y`. -/
theorem restrictIn_kpWeylUnipotentFamily (S : Set V) (Y : W → Adeles K) :
    D.restrictIn S (kpWeylUnipotentFamily D hA Y) =
      kpWeylUnipotentFamily D hA (kpPlaceSetIdempotent S • Y) := by
  rw [kpWeylUnipotentFamily, restrictIn_kpUnipotentLocalFamily, ← weylInversionMatrix_smul]
  rfl

/-- The restriction to the complement of `S` of the family of `Y` is the family of
`Y - 1_S • Y`. -/
theorem restrictIn_compl_kpWeylUnipotentFamily (S : Set V) (Y : W → Adeles K) :
    D.restrictIn Sᶜ (kpWeylUnipotentFamily D hA Y) =
      kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S • Y) := by
  rw [kpWeylUnipotentFamily, restrictIn_compl_kpUnipotentLocalFamily, ← weylInversionMatrix_smul,
    sub_smul, one_smul]
  rfl

omit [NeZero n] in
/-- The restriction to `S` of `restrictIn S x * b` is the restriction of `x * b`. -/
theorem restrictIn_restrictIn_mul (S : Set V) (x b : D.RestrictedLocalCovers) :
    D.restrictIn S (D.restrictIn S x * b) = D.restrictIn S (x * b) := by
  rw [map_mul, map_mul, RestrictedProductCocycleData.restrictIn_restrictIn]

omit [NeZero n] in
/-- The restriction to the complement of `S` of `restrictIn S x * b` is that of `b`. -/
theorem restrictIn_compl_restrictIn_mul (S : Set V) (x b : D.RestrictedLocalCovers) :
    D.restrictIn Sᶜ (D.restrictIn S x * b) = D.restrictIn Sᶜ b := by
  have h1 : D.restrictIn Sᶜ (D.restrictIn S x) = 1 := by
    simpa only [compl_compl] using D.restrictIn_restrictIn_compl Sᶜ x
  rw [map_mul, h1, one_mul]

/-- **Membership of the unipotent lift in `G̃_𝔸(S)` in coordinates.** If every place outside `S`
is tame, the image of the family of `Y` lies in `G̃_𝔸(S)` exactly when every coordinate of `Y` is
integral at every place outside `S`. -/
theorem coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff {S : Finset V}
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) (Y : W → Adeles K) :
    D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S ↔
      ∀ v ∉ S, ∀ q, kpAdeleEval v (Y q) ∈ O v := by
  rw [kpWeylUnipotentFamily, coverMap_kpUnipotentLocalFamily_mem_kpPlaceSetCover_iff D hA hS]
  constructor
  · intro h v hv q
    have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2.1
    have h' := h v hv q.1.1 q.1.2 hlt
    rwa [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hlt,
      weylInversionMatrix_apply_coe] at h'
  · intro h v hv i j hij
    rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij]
    simp only [weylInversionMatrix, Matrix.of_apply]
    split_ifs with hq
    · exact h v hv _
    · rw [map_zero]
      exact zero_mem _

/-- Outside `S` the coordinates of `Y - 1_S • Y` are those of `Y`. -/
theorem kpAdeleEval_sub_kpPlaceSetIdempotent_smul_of_notMem {S : Set V} {v : V} (hv : v ∉ S)
    (Y : W → Adeles K) (q : W) :
    kpAdeleEval v ((Y - kpPlaceSetIdempotent S • Y) q) = kpAdeleEval v (Y q) := by
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    kpAdeleEval_kpPlaceSetIdempotent_of_notMem hv, zero_mul, sub_zero]

/-- The lift of `Y` lies in `G̃_𝔸(S)` exactly when the lift of `Y - 1_S • Y` does. -/
theorem coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff {S : Finset V}
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) (Y : W → Adeles K) :
    D.coverMap (kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent (S : Set V) • Y)) ∈
        kpPlaceSetCover D S ↔
      D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S := by
  rw [coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS,
    coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS]
  refine forall₂_congr fun v hv => forall_congr' fun q => ?_
  rw [kpAdeleEval_sub_kpPlaceSetIdempotent_smul_of_notMem (S := (S : Set V)) (by exact_mod_cast hv)]

variable (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)

/-- The factor outside `S` of the Jacquet integrand: for the family `y` equal to the restriction of
`a` to the complement of `S` times the family of `Z`, the product of the values `Φ v (y v)` over
the places outside `S`, the Borel height of the image of `y`, and `ψ̄` of the sum of the coordinates
of `Z` just above the diagonal. -/
def kpAwayWhittakerFactor (S : Set V) (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle)
    (a : D.RestrictedLocalCovers) (Z : W → Adeles K) : ℂ :=
  (∏ᶠ v ∈ Sᶜ, Φ v ((D.restrictIn Sᶜ a * kpWeylUnipotentFamily D hA Z) v)) *
    borelIwasawaHeightCharacter ν
      (kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn Sᶜ a * kpWeylUnipotentFamily D hA Z))) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)

/-- The factor outside `S` depends only on the restriction of `a` to the complement of `S`. -/
theorem kpAwayWhittakerFactor_restrictIn_mul (S : Set V) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (x b : D.RestrictedLocalCovers) (Z : W → Adeles K) :
    kpAwayWhittakerFactor D hA Φ S ν ψ (D.restrictIn S x * b) Z =
      kpAwayWhittakerFactor D hA Φ S ν ψ b Z := by
  rw [kpAwayWhittakerFactor, kpAwayWhittakerFactor, restrictIn_compl_restrictIn_mul]

/-- **Factorization of the Jacquet integrand along `S`.** Let `S` be a finite set of places
containing the archimedean places and `f` a pure tensor, `f (D.coverMap x) = ∏ᶠ v, F v (x v)`,
such that at every place `v` outside `S` the factor `F v` equals `1` on `D.liftedLevel v` and
equals `Φ v`. Then for every family `a`
and coordinates `Y`, the value of the flat family `f_ν` at the image of `a · x_Y` times
`ψ̄(∑ Y_{i,i+1})` is the same expression for the restriction of `a` to `S` and `1_S • Y`, times
`kpAwayWhittakerFactor` at `a` and `Y - 1_S • Y`. -/
theorem flatBorelFamily_coverMap_mul_kpWeylUnipotentFamily {S : Set V} (hS : S.Finite)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (f : D.cocycle.Extension → ℂ) (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hF : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v))
    (hΦ : ∀ v ∉ S, F v = Φ v) (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle)
    (a : D.RestrictedLocalCovers) (Y : W → Adeles K) :
    flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
        (D.coverMap (a * kpWeylUnipotentFamily D hA Y)) *
      ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) =
    (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
        (D.coverMap (D.restrictIn S a * kpWeylUnipotentFamily D hA (kpPlaceSetIdempotent S • Y))) *
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (kpPlaceSetIdempotent S • Y))) : Circle) : ℂ)) *
    kpAwayWhittakerFactor D hA Φ S ν ψ a (Y - kpPlaceSetIdempotent S • Y) := by
  set z := a * kpWeylUnipotentFamily D hA Y with hz
  have hzS : D.restrictIn S z =
      D.restrictIn S a * kpWeylUnipotentFamily D hA (kpPlaceSetIdempotent S • Y) := by
    rw [hz, map_mul, restrictIn_kpWeylUnipotentFamily]
  have hzSc : D.restrictIn Sᶜ z =
      D.restrictIn Sᶜ a * kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S • Y) := by
    rw [hz, map_mul, restrictIn_compl_kpWeylUnipotentFamily]
  have hfz : f (D.coverMap z) =
      f (D.coverMap (D.restrictIn S z)) * ∏ᶠ v ∈ Sᶜ, Φ v (D.restrictIn Sᶜ z v) := by
    rw [hf, hf, RestrictedProductCocycleData.finprod_restrictIn F hS hF,
      RestrictedProductCocycleData.finprod_eq_finprod_mem_mul_finprod_mem_compl _ S
        (RestrictedProductCocycleData.finite_mulSupport_of_eq_one_off F hS hF z)]
    congr 1
    refine finprod_mem_congr rfl fun v hv => ?_
    rw [RestrictedProductCocycleData.restrictIn_apply_of_mem z hv, hΦ v hv]
  have hψ : ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) =
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (kpPlaceSetIdempotent S • Y))) : Circle) : ℂ) *
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (Y - kpPlaceSetIdempotent S • Y))) : Circle) : ℂ) := by
    conv_lhs => rw [← add_sub_cancel (kpPlaceSetIdempotent S • Y) Y]
    rw [weylInversionMatrix_add, simpleRootEntrySum_add, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul]
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, flatBorelFamily_eq_borelIwasawaHeightCharacter,
    borelIwasawaHeightCharacter_projection_coverMap_eq_mul D hSinf ν z, hfz, hψ, ← hzS,
    kpAwayWhittakerFactor, ← hzSc]
  ring

/-- The Jacquet integrand at the image of a family `x`, when `xb` is a family whose image is the
inverse of the lift of the longest permutation matrix, is the value at the image of
`x * xb * x_Y` times `ψ̄`. -/
theorem kpJacquetIntegrand_coverMap
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ψ : AddChar (Adeles K) Circle) (f : D.cocycle.Extension → ℂ)
    (x xb : D.RestrictedLocalCovers)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    (Y : W → Adeles K) :
    letI := D.adelicTopology
    kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ f
        (D.coverMap x) Y =
      f (D.coverMap (x * xb * kpWeylUnipotentFamily D hA Y)) *
        ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) := by
  let := D.adelicTopology
  rw [kpJacquetIntegrand, borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ,
    ← hxb, map_mul, map_mul]
  rfl

end Cover

end Langlands.KazhdanPatterson
