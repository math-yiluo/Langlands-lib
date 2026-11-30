import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetStatement
import Langlands.Global.Factors.CuspidalPairEisensteinLocalNumeratorReduction
import Langlands.Global.RankinSelberg.InfiniteWhittakerSliceProof
import Langlands.Global.RankinSelberg.RealPlaceWhittakerRange
import Langlands.Global.RankinSelberg.ComplexPlaceWhittakerRange
import Langlands.Global.RankinSelberg.InfiniteWhittakerActualRanges
import Langlands.Global.ArchimedeanPlaceSplitting
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.CuspidalAdmissible.Existence

/-! # Products of local Whittaker functions in the archimedean Whittaker space

For an actual cuspidal realization `T`, a standard additive character `ψ` and a finite set `S`
of finite places with nonzero archimedean Whittaker space `whittakerSpace T ψ hψ S`, every
product over the archimedean places of functions in the exact local Whittaker models of the
standard parameters of `T` belongs to that space. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical TensorProduct Matrix.Norms.Operator CategoryTheory.MonObj

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField Automorphic RankinSelbergGlobal InfinitePlaceFamily
open RankinSelbergGlobal.InfiniteWhittakerSlice
open LocalFactor.Archimedean HeckeFunctionalEquation

section Components

variable {F : Type u} [Field F] [NumberField F] (n : ℕ)

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

/-- The real-place component of an archimedean matrix group element, in mixed coordinates. -/
def realComponent (v : RP) (g : InfiniteAdelicGL F n) : Langlands.GeneralLinear n ℝ :=
  ArchimedeanGL.realPlaceGLProjection v (archimedeanGLCoordinates F n g)

/-- The complex-place component of an archimedean matrix group element, in mixed
coordinates. -/
def complexComponent (w : CP) (g : InfiniteAdelicGL F n) : Langlands.GeneralLinear n ℂ :=
  ArchimedeanGL.complexPlaceGLProjection w (archimedeanGLCoordinates F n g)

/-- The product `g ↦ ∏_v W_v(g_v) ∏_w W_w(g_w)` of functions on the local groups at the real
places `v` and at the complex places `w`. -/
def placeProduct (WR : RP → Langlands.GeneralLinear n ℝ → ℂ)
    (WC : CP → Langlands.GeneralLinear n ℂ → ℂ) (g : InfiniteAdelicGL F n) : ℂ :=
  (∏ v, WR v (realComponent n v g)) * ∏ w, WC w (complexComponent n w g)

/-- The tuple of local components indexed by all infinite places. -/
def placeTuple (g : InfiniteAdelicGL F n) : ∀ i : Index F, PlaceGroup n i
  | .inl v => realComponent n v g
  | .inr w => complexComponent n w g

omit [NumberField F] in
theorem placeGL_components (a : ArchimedeanGL F n) :
    placeGL F n (fun v => ArchimedeanGL.realPlaceGLProjection v a,
      fun w => ArchimedeanGL.complexPlaceGLProjection w a) = a := by
  apply Units.ext
  exact Matrix.ext fun _ _ => Prod.ext rfl rfl

theorem adelicPoint_eq_placeTuplePoint (g : InfiniteAdelicGL F n) :
    adelicPoint F n (archimedeanGLCoordinates F n g) 1 = placeTuplePoint n (placeTuple n g) := by
  exact congrArg (fun a => adelicPoint F n a 1) (placeGL_components n _).symm

end Components

section ProductFormula

universe uI uA uB

private theorem eq_product_of_update' {I : Type uI} [Fintype I] [DecidableEq I]
    {A : I → Type uA} (C : (∀ i, A i) → ℂ) (f : ∀ i, A i → ℂ) (b₀ : ∀ i, A i)
    (h₀ : ∀ i, f i (b₀ i) = 1)
    (hslice : ∀ i b, ∃ c : ℂ, ∀ x, C (Function.update b i x) = c * f i x)
    (b : ∀ i, A i) :
    C b = C b₀ * ∏ i, f i (b i) := by
  have step (i : I) (a : ∀ i, A i) (x : A i) :
      C (Function.update a i x) = C (Function.update a i (b₀ i)) * f i x := by
    obtain ⟨c, hc⟩ := hslice i a
    rw [hc x, hc (b₀ i), h₀, mul_one]
  let a (E : Finset I) (i : I) : A i := if i ∈ E then b i else b₀ i
  have hprod (E : Finset I) : C (a E) = C b₀ * ∏ i ∈ E, f i (b i) := by
    induction E using Finset.induction_on with
    | empty => simp [a]
    | @insert i E hi ih =>
      have hinsert : a (insert i E) = Function.update (a E) i (b i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [a]
        · simp [a, h]
      have hreset : Function.update (a E) i (b₀ i) = a E := by simp [a, hi]
      rw [hinsert, step, hreset, ih, Finset.prod_insert hi]
      ac_rfl
  simpa only [a, Finset.mem_univ, ite_true] using hprod Finset.univ

private theorem map_update' {I : Type uI} [DecidableEq I] {A : I → Type uA} {B : I → Type uB}
    (f : ∀ i, A i → B i) (a : ∀ i, A i) (i : I) (x : A i) :
    (fun j => f j (Function.update a i x j)) = Function.update (fun j => f j (a j)) i (f i x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- A function of paired coordinates whose slices are multiples of fixed normalized functions
equals its value at the normalizing tuple times the product of those functions. -/
theorem eq_product_of_paired_updates' {I : Type uI} [Fintype I] [DecidableEq I]
    {A : I → Type uA} {B : I → Type uB}
    (C : (∀ i, A i) → (∀ i, B i) → ℂ) (f : ∀ i, A i → B i → ℂ)
    (a₀ : ∀ i, A i) (b₀ : ∀ i, B i) (h₀ : ∀ i, f i (a₀ i) (b₀ i) = 1)
    (hslice : ∀ i a b, ∃ c : ℂ, ∀ x y,
      C (Function.update a i x) (Function.update b i y) = c * f i x y)
    (a : ∀ i, A i) (b : ∀ i, B i) :
    C a b = C a₀ b₀ * ∏ i, f i (a i) (b i) := by
  let L (p : ∀ i, A i × B i) := C (fun i => (p i).1) (fun i => (p i).2)
  have hL (i : I) (p : ∀ i, A i × B i) :
      ∃ c : ℂ, ∀ q : A i × B i, L (Function.update p i q) = c * f i q.1 q.2 := by
    obtain ⟨c, hc⟩ := hslice i (fun j => (p j).1) (fun j => (p j).2)
    refine ⟨c, fun q => ?_⟩
    exact (congrArg₂ C (map_update' (fun _ => Prod.fst) p i q)
      (map_update' (fun _ => Prod.snd) p i q)).trans (hc q.1 q.2)
  exact eq_product_of_update' L (fun i p => f i p.1 p.2) (fun i => (a₀ i, b₀ i)) h₀ hL
    (fun i => (a i, b i))

end ProductFormula

section Tensor

/-- A vector space over `ℂ` has a basis, for its given additive monoid structure. -/
theorem nonempty_basis.{w} (N : Type w) [AddCommMonoid N] [Module ℂ N] :
    Nonempty (Σ κ : Type w, Module.Basis κ ℂ N) := by
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup ℂ
  exact ⟨⟨_, Module.Basis.ofVectorSpace ℂ N⟩⟩

/-- Let `e : M ⊗ N ≃ V` carry a family of operators `φ j ⊗ 1` to operators `ρ j`, and let
`x ∈ V` be fixed by every `ρ j` with `Λ x ≠ 0`. Then some `a ∈ M` is fixed by every `φ j` and `Λ (e (a ⊗ t)) ≠ 0` for some `t ∈ N`. -/
theorem exists_fixed_tmul_ne_zero {M N V : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] [AddCommMonoid V] [Module ℂ V] {J : Type*} (φ : J → M →ₗ[ℂ] M) (ρ : J → V →ₗ[ℂ] V) (e : M ⊗[ℂ] N ≃ₗ[ℂ] V)
    (he : ∀ j a t, e (φ j a ⊗ₜ t) = ρ j (e (a ⊗ₜ t)))
    (Λ : V →ₗ[ℂ] ℂ) (x : V) (hx : ∀ j, ρ j x = x) (hΛ : Λ x ≠ 0) :
    ∃ a : M, (∀ j, φ j a = a) ∧ ∃ t : N, Λ (e (a ⊗ₜ t)) ≠ 0 := by
  classical
  obtain ⟨⟨κ, 𝒞⟩⟩ := nonempty_basis N
  let Y := e.symm x
  let c := TensorProduct.equivFinsuppOfBasisRight 𝒞 Y
  have hY : Y = c.sum fun k m => m ⊗ₜ[ℂ] 𝒞 k := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply 𝒞 c, LinearEquiv.symm_apply_apply]
  have hcoef (j : J) (z : M ⊗[ℂ] N) (k) :
      TensorProduct.equivFinsuppOfBasisRight 𝒞 (e.symm (ρ j (e z))) k =
        φ j (TensorProduct.equivFinsuppOfBasisRight 𝒞 z k) := by
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
      rw [← he, LinearEquiv.symm_apply_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
    | add z w hz hw =>
      simp only [map_add, Finsupp.add_apply, hz, hw]
  have hfix (j : J) (k) : φ j (c k) = c k := by
    rw [← hcoef j Y k]
    change TensorProduct.equivFinsuppOfBasisRight 𝒞 (e.symm (ρ j (e (e.symm x)))) k = c k
    rw [LinearEquiv.apply_symm_apply, hx j]
  have hsum : Λ x = c.sum fun k m => Λ (e (m ⊗ₜ[ℂ] 𝒞 k)) := by
    have hx' : x = e Y := (e.apply_symm_apply x).symm
    rw [hx', hY, Finsupp.sum, map_sum, map_sum, Finsupp.sum]
  rw [hsum, Finsupp.sum] at hΛ
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΛ
  exact ⟨c k, fun j => hfix j k, 𝒞 k, hk⟩

/-- A linear functional on an indexed tensor product that is nonzero somewhere is nonzero on a
pure tensor. -/
theorem exists_tprod_ne_zero {I : Type*} [Fintype I] {s : I → Type*}
    [∀ i, AddCommMonoid (s i)] [∀ i, Module ℂ (s i)]
    (L : (⨂[ℂ] i, s i) →ₗ[ℂ] ℂ) {t : ⨂[ℂ] i, s i} (ht : L t ≠ 0) :
    ∃ b : ∀ i, s i, L (PiTensorProduct.tprod ℂ b) ≠ 0 := by
  by_contra h
  push Not at h
  apply ht
  have hL : L = 0 := PiTensorProduct.ext (MultilinearMap.ext fun b => by
    change L (PiTensorProduct.tprod ℂ b) = 0
    exact h b)
  rw [hL, LinearMap.zero_apply]

end Tensor

section Comparison

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

local instance : AddCommGroup (RationalInvariantFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F (r + 1)) := Submodule.addCommGroup _
local instance (T : CuspidalOperatorRealization F r) : AddCommGroup T.Space :=
  Submodule.addCommGroup _

variable (T : CuspidalOperatorRealization F r) (ψ : AddChar (Adeles F) ℂ)
  (hψ : IsStandardAdditiveCharacter F ψ) (S : Finset (FinitePlace F))

set_option maxHeartbeats 4000000 in
/-- A nonzero Whittaker space for `S` contains the coefficient of a vector spherical outside `S`
with a nonzero value. -/
theorem exists_spherical_coefficient_ne_zero (hW : whittakerSpace T ψ hψ S ≠ ⊥) :
    ∃ x ∈ sphericalSubmodule T S, ∃ g : InfiniteAdelicGL F (r + 1),
      (ArchimedeanWhittakerEvaluation.coefficient T ψ hψ 1 x).val g ≠ 0 := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
  refine ⟨x, hx, ?_⟩
  by_contra h
  push Not at h
  exact hy0 (hxy ▸ Subtype.ext (funext h))

include hψ in
set_option maxHeartbeats 20000000 in
/-- A vector spherical outside `S` with a nonzero coefficient gives a finite tensor `a` such
that `a` with every infinite tensor is spherical outside `S`, and a pure infinite tensor with
`a` has a nonzero Whittaker coefficient. -/
theorem exists_spherical_pure_ne_zero (P : CuspidalSpectralPresentation.{u, u} T)
    (hP : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (x : T.Space) (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (g : InfiniteAdelicGL F (r + 1))
    (hg : cuspWhittaker F T ψ x (adelicPoint F (r + 1) (archimedeanGLCoordinates F (r + 1) g) 1)
      ≠ 0) :
    ∃ a : FiniteTensor P,
      (∀ t : ⨂[ℂ] i, (T.placeDensityModels.subspace i : Type u),
        RankinSelbergGlobal.IsSphericalOutside F T S (P.allPlaceTensorEquiv hP (a ⊗ₜ[ℂ] t))) ∧
      ∃ b : ∀ i : Index F, T.placeDensityModels.subspace i,
        tensorWhittaker P hP ψ a b (placeTuple (r + 1) g) ≠ 0 := by
  let J := {d : FiniteAdelicGL F (r + 1) // ∃ v ∉ S, ∃ κ ∈ FiniteAdelicGL.localIntegral F (r + 1) v,
    d = FiniteAdelicGL.localInclusion F (r + 1) v κ}
  let p := adelicPoint F (r + 1) (archimedeanGLCoordinates F (r + 1) g) 1
  let Λ : T.Space →ₗ[ℂ] ℂ :=
    { toFun := fun y => cuspWhittaker F T ψ y p
      map_add' := fun y z => UnramifiedWhittaker.cuspWhittaker_add F ψ hψ T y z p
      map_smul' := fun c y => UnramifiedWhittaker.cuspWhittaker_smul F ψ T c y p }
  let e := P.allPlaceTensorEquiv hP
  have he : ∀ (j : J) (a : FiniteTensor P)
      (t : ⨂[ℂ] i, (T.placeDensityModels.subspace i : Type u)),
      e (P.finiteTensorRepresentation j.1 a ⊗ₜ[ℂ] t) =
        T.realization.finiteRepresentation j.1 (e (a ⊗ₜ[ℂ] t)) :=
    fun j a t => P.allPlaceTensorEquiv_finite hP j.1 a t
  have hxJ : ∀ j : J, T.realization.finiteRepresentation j.1 x = x := by
    intro j
    obtain ⟨v, hv, κ, hκ, hj⟩ := j.2
    rw [hj]
    exact hx v hv κ hκ
  have hΛ : Λ x ≠ 0 := hg
  obtain ⟨a, ha, t, ht⟩ := exists_fixed_tmul_ne_zero
    (fun j : J => P.finiteTensorRepresentation j.1)
    (fun j : J => T.realization.finiteRepresentation j.1) e he Λ x hxJ hΛ
  obtain ⟨b, hb⟩ := exists_tprod_ne_zero (Λ.comp (e.toLinearMap.comp
    (TensorProduct.mk ℂ _ _ a))) ht
  refine ⟨a, fun t v hv κ hκ => ?_, b, ?_⟩
  · have h := he ⟨_, v, hv, κ, hκ, rfl⟩ a t
    rw [ha ⟨_, v, hv, κ, hκ, rfl⟩] at h
    exact h.symm
  · have hp : p = placeTuplePoint (r + 1) (placeTuple (r + 1) g) :=
      adelicPoint_eq_placeTuplePoint (r + 1) g
    have hb' : cuspWhittaker F T ψ (e (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)) p ≠ 0 := hb
    rw [hp] at hb'
    exact hb'

/-- The slice comparison of `ModelData` gives the product formula for the global
coefficient of a pure tensor. -/
theorem tensorWhittaker_eq_mul_prod (P : CuspidalSpectralPresentation.{u, u} T)
    (hP : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (D : ModelData P hP ψ) (a : FiniteTensor P)
    (b₀ : ∀ i : Index F, T.placeDensityModels.subspace i) (h₀ : ∀ i, D.model i (b₀ i) 1 = 1)
    (b : ∀ i : Index F, T.placeDensityModels.subspace i) (g : PlaceTuple (F := F) (r + 1)) :
    tensorWhittaker P hP ψ a b g =
      tensorWhittaker P hP ψ a b₀ 1 * ∏ i, D.model i (b i) (g i) :=
  eq_product_of_paired_updates' (tensorWhittaker P hP ψ a) (fun i v h => D.model i v h) b₀ 1
    h₀ (D.slice a) b g

include hψ in
set_option maxHeartbeats 20000000 in
/-- Every product over the archimedean places of functions in the exact local Whittaker models
of the standard parameters of `T` belongs to the archimedean Whittaker space for `S`, provided
that space is nonzero. -/
theorem exists_whittakerSpace_placeProduct (hW : whittakerSpace T ψ hψ S ≠ ⊥)
    (dR : RP → List RealBlock) (hdR : ∀ v, T.realization.HasRealPlaceParameter v (dR v))
    (dC : CP → List ComplexCharacterData)
    (hdC : ∀ w, T.realization.HasComplexPlaceParameter w (dC w))
    (aR : RP → ℝˣ) (haR : ∀ v, IsRealAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) v.1 v.2 (aR v))
    (aC : CP → ℂˣ) (haC : ∀ w, IsComplexAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) w.1 w.2 (aC w))
    (WR : RP → Langlands.GeneralLinear (r + 1) ℝ → ℂ)
    (hWR : ∀ v, WR v ∈ realWhittakerModel r (dR v) (aR v))
    (WC : CP → Langlands.GeneralLinear (r + 1) ℂ → ℂ)
    (hWC : ∀ w, WC w ∈ complexWhittakerModel r (dC w) (aC w)) :
    ∃ f ∈ whittakerSpace T ψ hψ S, ∀ g, f.val g = placeProduct (r + 1) WR WC g := by
  let ψu := CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ
  have hψu : ψu.complex = ψ := CuspidalPairEisensteinLocalNumerator.unitaryCharacter_complex ψ hψ
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r T
  obtain ⟨P, hP⟩ := T.exists_presentation_of_finiteSlice A hI hA
  obtain ⟨D⟩ := infiniteWhittakerSliceModel F r T P hP ψ hψ dR hdR dC hdC
  obtain ⟨x, hx, g₀, hg₀⟩ := exists_spherical_coefficient_ne_zero T ψ hψ S hW
  obtain ⟨a, ha, b₁, hb₁⟩ := exists_spherical_pure_ne_zero T ψ hψ S P hP x hx g₀ hg₀
  choose b₀ h₀ using D.normalized
  have hR : ∀ v : RP, ∃ b, D.model (.inl v) b = WR v := by
    intro v
    obtain ⟨y, hy⟩ := realPlaceWhittakerRange F ψu
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter_diagonal ψ hψ) r T v (dR v)
      (hdR v) (aR v) (haR v) (WR v) (hWR v)
    refine exists_model_real D hψ v (WR v) ⟨y, 1, funext fun g => ?_⟩
    rw [finitePoint_one]
    rw [mul_one, hy g, hψu]
  have hC : ∀ w : CP, ∃ b, D.model (.inr w) b = WC w := by
    intro w
    obtain ⟨y, hy⟩ := complexPlaceWhittakerRange F ψu
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter_diagonal ψ hψ) r T w (dC w)
      (hdC w) (aC w) (haC w) (WC w) (hWC w)
    refine exists_model_complex D hψ w (WC w) ⟨y, 1, funext fun g => ?_⟩
    rw [finitePoint_one]
    rw [mul_one, hy g, hψu]
  choose bR hbR using hR
  choose bC hbC using hC
  let b : ∀ i : Index F, T.placeDensityModels.subspace i
    | .inl v => bR v
    | .inr w => bC w
  let κ := tensorWhittaker P hP ψ a b₀ 1
  have hκ : κ ≠ 0 := by
    intro h
    exact hb₁ ((tensorWhittaker_eq_mul_prod T ψ P hP D a b₀ h₀ b₁ (placeTuple (r + 1) g₀)).trans
      (mul_eq_zero_of_left h _))
  let e := P.allPlaceTensorEquiv hP
  let y : T.Space := κ⁻¹ • e (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)
  have hy : y ∈ sphericalSubmodule T S := Submodule.smul_mem _ _ (ha _)
  refine ⟨ArchimedeanWhittakerEvaluation.coefficient T ψ hψ 1 y,
    Submodule.mem_map_of_mem hy, fun g => ?_⟩
  have hval : cuspWhittaker F T ψ (e (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b))
      (placeTuplePoint (r + 1) (placeTuple (r + 1) g)) =
        κ * ∏ i, D.model i (b i) (placeTuple (r + 1) g i) :=
    tensorWhittaker_eq_mul_prod T ψ P hP D a b₀ h₀ b (placeTuple (r + 1) g)
  have hprod : ∏ i, D.model i (b i) (placeTuple (r + 1) g i) = placeProduct (r + 1) WR WC g := by
    rw [Fintype.prod_sum_type]
    unfold placeProduct
    congr 1
    · exact Finset.prod_congr rfl fun v _ => congrFun (hbR v) _
    · exact Finset.prod_congr rfl fun w _ => congrFun (hbC w) _
  change cuspWhittaker F T ψ y (adelicPoint F (r + 1) (archimedeanGLCoordinates F (r + 1) g) 1) =
    placeProduct (r + 1) WR WC g
  rw [UnramifiedWhittaker.cuspWhittaker_smul, adelicPoint_eq_placeTuplePoint, hval, hprod,
    ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]

end Comparison

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
