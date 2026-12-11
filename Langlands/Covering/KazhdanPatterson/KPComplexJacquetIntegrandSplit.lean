import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors

/-!
# Splitting the Jacquet integrand into a finite and a complex factor

Let `K` be a totally complex number field and `j` a family of homomorphic sections of the local
covers at the complex places. For a section `f` that factors as
`f(g · kpAdelicComplexLift D j x) = G(g) ∏_v F_v(x_v)` with `g` in the finite cover, the Jacquet
integrand of the flat family `f_ν` at `1` splits, along the idempotent adele `1_∞` of the
archimedean places, into a factor depending only on `1_∞ • Y` and on the complex functions `F_v`,
and a factor depending only on `Y - 1_∞ • Y` and on `G`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S∞" => kpArchimedeanPlaces K

section Coordinates

omit [NeZero n] in
/-- The complex coordinates of a product of families are the products of the coordinates. -/
theorem kpComplexCoordinates_mul (y y' : D.RestrictedLocalCovers)
    (v : NumberField.InfinitePlace K) :
    kpComplexCoordinates D (y * y') v =
      kpComplexCoordinates D y v * kpComplexCoordinates D y' v := by
  unfold kpComplexCoordinates
  rw [← map_mul, ← map_mul]
  rfl

variable {D} {j : KPComplexPlaceLiftFamily D}

omit [NeZero n] in
/-- A family whose complex components are splittings `j v (g v)` has complex coordinates `g`. -/
theorem kpComplexCoordinates_of_eq
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {y : D.RestrictedLocalCovers} {g : NumberField.InfinitePlace K → GeneralLinear r ℂ}
    (hy : ∀ v, y (.inr v) = j v (g v)) (v : NumberField.InfinitePlace K) :
    kpComplexCoordinates D y v = g v := by
  rw [kpComplexCoordinates, hy, hsec]

omit [NeZero n] in
/-- Multiplying a family on the right by the splittings of complex matrices does not change its
central defect. -/
theorem kpComplexDefect_mul_of_eq
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (y : D.RestrictedLocalCovers) {y' : D.RestrictedLocalCovers}
    {g : NumberField.InfinitePlace K → GeneralLinear r ℂ}
    (hy' : ∀ v, y' (.inr v) = j v (g v)) (v : NumberField.InfinitePlace K) :
    kpComplexDefect D j (y * y') v = kpComplexDefect D j y v := by
  unfold kpComplexDefect
  rw [kpComplexCoordinates_mul, kpComplexCoordinates_of_eq hsec hy', map_mul]
  change (y (.inr v) * y' (.inr v) * (j v (kpComplexCoordinates D y v) * j v (g v))⁻¹).left = _
  rw [hy', mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- The complex matrix of the upper unitriangular matrix with coordinates `Y` at the positions of
the longest permutation, at the complex place `v`. -/
def kpComplexWeylUnipotent (Y : W → Adeles K) (v : NumberField.InfinitePlace K) :
    GeneralLinear r ℂ :=
  kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
    (kpUpperUnipotentEval (.inr v) (borelMatrixUpperUnipotent (weylInversionMatrix Fin.revPerm Y))).val

/-- At a complex place the family of canonical unipotent lifts is given by the splitting. -/
theorem kpWeylUnipotentFamily_inr
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (Y : W → Adeles K) (v : NumberField.InfinitePlace K) :
    kpWeylUnipotentFamily D hA Y (.inr v) = j v (kpComplexWeylUnipotent Y v) := by
  rw [kpWeylUnipotentFamily, kpUnipotentLocalFamily_apply,
    kpLocalUpperUnipotentLift_inr_apply D hA hsec]
  rfl

/-- The complex matrices depend only on the archimedean components of the coordinates. -/
theorem kpComplexWeylUnipotent_smul (Y : W → Adeles K) (v : NumberField.InfinitePlace K) :
    kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v = kpComplexWeylUnipotent Y v := by
  unfold kpComplexWeylUnipotent
  rw [weylInversionMatrix_smul, kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_one
    (kpAdeleEval_kpPlaceSetIdempotent_of_mem (inr_mem_kpArchimedeanPlaces v))]

end Coordinates

section Factors

variable {D} (j : KPComplexPlaceLiftFamily D) (xb : D.RestrictedLocalCovers)

/-- The element `x_f · ε` of the finite cover attached to coordinates `Z`: the image of the
restriction to the finite places of `xb · x_Z`, times the central defect of `xb` at the complex
places. -/
def kpFiniteCoverPart (Z : W → Adeles K) : kpFiniteAdelicCover D :=
  ⟨D.coverMap (D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA Z)) *
      inl D.cocycle (∏ v, kpComplexDefect D j xb v),
    mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
      (inl_mem_kpFiniteAdelicCover D _)⟩

/-- The finite factor of the Jacquet integrand: `G` at `kpFiniteCoverPart`, times the Borel height
character of its finite-place part, times `ψ̄` of the sum of the coordinates of `Z` just above the
diagonal. -/
def kpFiniteJacquetFactor (G : kpFiniteAdelicCover D → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (Z : W → Adeles K) : ℂ :=
  G (kpFiniteCoverPart hA j xb Z) *
    borelIwasawaHeightCharacter ν
      (p (D.coverMap (D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA Z)))) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)

/-- The complex factor of the Jacquet integrand: the product of the functions `F v` at the complex
matrices `τ_v(xb) · n(Z)_v`, times the Borel height character of their complex lift, times `ψ̄` of
the sum of the coordinates of `Z` just above the diagonal. -/
def kpArchimedeanJacquetFactor (F : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ)
    (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle) (Z : W → Adeles K) : ℂ :=
  (∏ v, F v (kpComplexCoordinates D xb v * kpComplexWeylUnipotent Z v)) *
    borelIwasawaHeightCharacter ν
      (p (kpAdelicComplexLift D j fun v => kpComplexCoordinates D xb v * kpComplexWeylUnipotent Z v)) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)

end Factors

section Split

variable {D}

/-- **Splitting of the Jacquet integrand.** If `xb` is a family whose image is `σ(w₀)⁻¹` and `f`
factors as `f(g · kpAdelicComplexLift D j x) = G(g) ∏_v F_v(x_v)` on the finite cover, then the
Jacquet integrand of `f_ν` at `1` is the complex factor at `1_∞ • Y` times the finite factor at
`Y - 1_∞ • Y`. -/
theorem kpJacquetIntegrand_one_eq_mul
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {f : D.cocycle.Extension → ℂ} {G : kpFiniteAdelicCover D → ℂ}
    {F : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ}
    (hf : IsKPComplexSectionFactorization D j f G F) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (Y : W → Adeles K) :
    letI := D.adelicTopology
    kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (flatBorelFamily p f ν) 1 Y =
      kpArchimedeanJacquetFactor j xb F ν ψ (kpPlaceSetIdempotent S∞ • Y) *
        kpFiniteJacquetFactor hA j xb G ν ψ (Y - kpPlaceSetIdempotent S∞ • Y) := by
  let := D.adelicTopology
  have hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S∞ :=
    inr_mem_kpArchimedeanPlaces
  have hint := kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ (flatBorelFamily p f ν) 1 xb hxb Y
  rw [map_one, one_mul] at hint
  rw [hint]
  set z := xb * kpWeylUnipotentFamily D hA Y with hz_def
  have hY : ∀ v, kpWeylUnipotentFamily D hA Y (.inr v) = j v (kpComplexWeylUnipotent Y v) :=
    kpWeylUnipotentFamily_inr hA hsec Y
  have hτ : kpComplexCoordinates D z =
      fun v => kpComplexCoordinates D xb v *
        kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v := by
    funext v
    rw [hz_def, kpComplexCoordinates_mul, kpComplexCoordinates_of_eq hsec hY,
      kpComplexWeylUnipotent_smul]
  have hd : ∀ v, kpComplexDefect D j z v = kpComplexDefect D j xb v :=
    kpComplexDefect_mul_of_eq hsec xb hY
  have hres : D.restrictIn S∞ᶜ z =
      D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S∞ • Y)) := by
    rw [hz_def, map_mul, map_mul, ← restrictIn_compl_kpWeylUnipotentFamily,
      RestrictedProductCocycleData.restrictIn_restrictIn]
  have hcomm := D.commute_coverMap_restrictIn_restrictIn_compl S∞ z z
  rw [coverMap_restrictIn_kpArchimedeanPlaces hsec z] at hcomm
  have hzsplit : D.coverMap z =
      (D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v)) *
        kpAdelicComplexLift D j (kpComplexCoordinates D z) := by
    rw [← D.coverMap_restrictIn_mul_restrictIn_compl S∞ z,
      coverMap_restrictIn_kpArchimedeanPlaces hsec z, hcomm.eq, mul_assoc]
  have hG : (⟨D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v),
      mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
        (inl_mem_kpFiniteAdelicCover D _)⟩ : kpFiniteAdelicCover D) =
      kpFiniteCoverPart hA j xb (Y - kpPlaceSetIdempotent S∞ • Y) := by
    apply Subtype.ext
    change D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v) =
      D.coverMap (D.restrictIn S∞ᶜ
        (xb * kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S∞ • Y))) *
      inl D.cocycle (∏ v, kpComplexDefect D j xb v)
    rw [hres, Finset.prod_congr rfl fun v _ => hd v]
  have hfz : f (D.coverMap z) =
      G (kpFiniteCoverPart hA j xb (Y - kpPlaceSetIdempotent S∞ • Y)) *
        ∏ v, F v (kpComplexCoordinates D z v) := by
    rw [hzsplit, ← hG]
    exact hf ⟨_, mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
      (inl_mem_kpFiniteAdelicCover D _)⟩ (kpComplexCoordinates D z)
  have hharch : borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn S∞ z))) =
      borelIwasawaHeightCharacter ν (p (kpAdelicComplexLift D j (kpComplexCoordinates D z))) := by
    rw [coverMap_restrictIn_kpArchimedeanPlaces hsec z, map_mul, kpNumberFieldAdelicProjection_inl,
      one_mul]
  have hψ : ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) =
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) *
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (Y - kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) := by
    conv_lhs => rw [← add_sub_cancel (kpPlaceSetIdempotent S∞ • Y) Y]
    rw [weylInversionMatrix_add, simpleRootEntrySum_add, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul]
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
    borelIwasawaHeightCharacter_projection_coverMap_eq_mul D hSinf ν z, hharch, hfz, hψ, hres,
    kpArchimedeanJacquetFactor, kpFiniteJacquetFactor, hτ]
  ring

end Split

end Langlands.KazhdanPatterson
