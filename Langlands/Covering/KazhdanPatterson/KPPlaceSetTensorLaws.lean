import Langlands.Covering.KazhdanPatterson.KPPlaceSetRestrictedTensor
import Langlands.Covering.KazhdanPatterson.KPPlaceSetLocalCharacters
import Langlands.Covering.KazhdanPatterson.KPRestrictedUnipotentLift
import Langlands.GroupTheory.RestrictedProductLocalCharts

/-!
# Global laws of a restricted tensor product on the number field cover

For local functions `F v` on the local covers of the number field cover of `GL_r(𝔸_K)` that are
genuine for one common character and equal to `1` on the lifted levels at almost all places, the
restricted tensor product `f = D.restrictedTensor F` inherits the global laws of the functions of
the induced space `borelInducedFunctions` from local laws of the `F v`:

* right invariance under the lift `D.liftedLevelAway S` of `∏_{v ∉ S} K_v` when every `F v` with
  `v ∉ S` is right invariant under the lifted level;
* the left law `f(m e) = ω'(m) δ_B^{1/2}(m) f(e)` for `m` in the restricted product `H̃_*` of the
  local subgroups `H v` when every `F v` transforms on the left under `H v` by the local character
  `kpLocalSphericalCharacter D H hB ω' v`, using the product formula of
  `kpLocalSphericalCharacter_productFormula`;
* left invariance under the block lifts of every unipotent lift family when every `F v` is left
  invariant under the canonical local lift of the upper unitriangular group, because every block
  lift is the image of the family of the canonical local lifts
  (`UnipotentLiftFamily.lift_eq_coverMap_kpRestrictedUpperUnipotentFamily`);
* finite level when every `F v` is right invariant under an open neighbourhood `N v` of the
  identity, which equals or contains the lifted level at almost all places, at least for the
  elements of `N v` over the identity when `v` is archimedean.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField
open NormalizedTwoCocycle.Extension (projection)
open RestrictedProductCocycleData
open Filter _root_.Topology
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  {χ : A →* ℂˣ} {F : ∀ v, (D.localCocycle v).Extension → ℂ}

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "p" => kpNumberFieldAdelicProjection D

omit [NeZero n] in
/-- Right invariance of the restricted tensor product under the lift of `∏_{v ∉ S} K_v` when the
local factors at the places outside `S` are right invariant under the lifted levels. -/
theorem IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway
    (hF : D.IsGenuineLocalFactors χ F) (S : Set V)
    (hloc : ∀ v ∉ S, ∀ g, ∀ k ∈ D.liftedLevel v, F v (g * k) = F v g)
    (y : D.cocycle.Extension) (hy : y ∈ D.liftedLevelAway S) (g : D.cocycle.Extension) :
    D.restrictedTensor F (g * y) = D.restrictedTensor F g := by
  obtain ⟨x, hx, h1, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
  refine hF.restrictedTensor_mul_coverMap (M := fun v => {k | k ∈ D.liftedLevel v ∧ (v ∈ S → k = 1)})
    ?_ (fun v => ⟨hx v, h1 v⟩) g
  rintro v g k ⟨hk, hkS⟩
  by_cases hv : v ∈ S
  · rw [hkS hv, mul_one]
  · exact hloc v hv g k hk

section LeftLaw

variable (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

/-- The left law of the restricted tensor product under the restricted product `H̃_*` of the local
subgroups `H v`: if every `F v` transforms on the left under `H v` by the local character
`λ_v = kpLocalSphericalCharacter D H hB ω' v`, then `f(m e) = ω'(m) δ_B^{1/2}(m) f(e)` for
`m ∈ H̃_*`. Here `H̃_*` lies over the diagonal torus and `ω'` is continuous. -/
theorem IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hF : D.IsGenuineLocalFactors χ F)
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (hω : letI := D.adelicTopology; Continuous ω')
    (hloc : ∀ v (m : H v) g, F v (m * g) = (kpLocalSphericalCharacter D H hB ω' v m : ℂ) * F v g)
    (m : kpAdelicLocalProduct D H) (e : D.cocycle.Extension) :
    D.restrictedTensor F (m * e) =
      (ω' m : ℂ) * (borelHalfModulus p ⟨m, hB m.2⟩ : ℂ) * D.restrictedTensor F e := by
  obtain ⟨_, x, hx, rfl⟩ := m
  have hx' : ∀ v, x v ∈ H v := hx
  let lam : ∀ v, E v → ℂ := fun v k =>
    if h : k ∈ H v then (kpLocalSphericalCharacter D H hB ω' v ⟨k, h⟩ : ℂ) else 0
  have hlam : ∀ v, lam v (x v) = (kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx' v⟩ : ℂ) :=
    fun v => by simp only [lam, hx' v, dite_true]
  obtain ⟨hfin, hprod⟩ := kpLocalSphericalCharacter_productFormula D H hB ω' hT hω x hx'
  have hfin' : Function.HasFiniteMulSupport fun v => lam v (x v) := by
    simpa only [Function.HasFiniteMulSupport, hlam] using hfin
  rw [hF.restrictedTensor_coverMap_mul (M := fun v => (H v : Set (E v))) (lam := lam) ?_ hx' hfin',
    finprod_congr hlam, hprod, coe_kpAdelicSphericalCharacter]
  intro v g k hk
  rw [hloc v ⟨k, hk⟩ g]
  have hk' : k ∈ H v := hk
  simp only [lam, hk', dite_true]

end LeftLaw

/-- Left invariance of the restricted tensor product under the block lifts of a unipotent lift
family, when every local factor is left invariant under the canonical local lift of the upper
unitriangular group. -/
theorem IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul
    (hA : ∀ a : A, a ^ n = 1) (hF : D.IsGenuineLocalFactors χ F)
    (hloc : ∀ v (u : upperUnipotent r (KTheory.placeCompletion K v)) g,
      F v (kpLocalUpperUnipotentLift D hA v u * g) = F v g)
    [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
    (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ) {a b : ℕ} (h : a + b = r)
    (X : AdelicBlockUnipotent K a b) (e : D.cocycle.Extension) :
    D.restrictedTensor F (U.lift h X * e) = D.restrictedTensor F e := by
  rw [UnipotentLiftFamily.lift_eq_coverMap_kpRestrictedUpperUnipotentFamily D hA U h X,
    hF.restrictedTensor_coverMap_mul (M := fun v => Set.range (kpLocalUpperUnipotentLift D hA v))
      (lam := fun _ _ => 1) ?_ (fun v => ⟨_, (kpRestrictedUpperUnipotentFamily_apply D hA _ v).symm⟩)
      (by simp [Function.HasFiniteMulSupport]),
    finprod_one, one_mul]
  rintro v g _ ⟨u, rfl⟩
  rw [hloc, one_mul]

section FiniteLevel

private theorem right_eq_one_of_infinite_eq_one (z : D.RestrictedLocalCovers)
    (h : AdelicGL.infinite K r (p (D.coverMap z)) = 1) (w : Langlands.Global.InfinitePlace K) :
    (z (.inr w)).right = 1 := by
  rw [← kpAdelicGLEval_projection_coverMap D z (.inr w)]
  apply Units.ext
  ext a b
  rw [kpAdelicGLEval_apply_val]
  have h1 := congrArg (fun g : InfiniteAdelicGL K r => (g.val a b) w) h
  simp only [AdelicGL.infinite_apply] at h1
  change ((p (D.coverMap z)).val a b).1 w = _
  rw [h1, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))

include hOpen in
/-- Finite level of the restricted tensor product: if, for open neighbourhoods `N v` of the
identity containing the lifted levels at almost all places, every `F v` is right invariant under
the elements of `N v` (under those lying over the identity when `v` is archimedean), then the
restricted tensor product has finite level. -/
theorem IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor (hF : D.IsGenuineLocalFactors χ F)
    (N : ∀ v, Set (D.localCocycle v).Extension) (hNo : ∀ v, IsOpen (N v))
    (hN1 : ∀ v, (1 : E v) ∈ N v)
    (hNL : ∀ᶠ v in cofinite, (D.liftedLevel v : Set (E v)) ⊆ N v)
    (hinv : ∀ v g, ∀ k ∈ N v, (∀ w : Langlands.Global.InfinitePlace K, v = .inr w → k.right = 1) →
      F v (g * k) = F v g) :
    letI := D.adelicTopology; HasFiniteLevel p (D.restrictedTensor F) := by
  let := D.adelicTopology
  let W : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox N
  have hW : IsOpen W := RestrictedProduct.isOpen_coordinateBox N hNo hNL
  have hW' : IsOpen (D.coverMap '' W) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hW
  have h1 : (1 : D.cocycle.Extension) ∈ D.coverMap '' W := ⟨1, fun v => hN1 v, map_one _⟩
  filter_upwards [hW'.mem_nhds h1]
  rintro _ ⟨z, hz, rfl⟩ hinf e
  refine hF.restrictedTensor_mul_coverMap
    (M := fun v => {k | k ∈ N v ∧ ∀ w : Langlands.Global.InfinitePlace K, v = .inr w → k.right = 1}) ?_ ?_ e
  · rintro v g k ⟨hk, hkw⟩
    exact hinv v g k hk hkw
  · intro v
    refine ⟨hz v, ?_⟩
    rintro w rfl
    exact right_eq_one_of_infinite_eq_one D z hinf w

end FiniteLevel

end Langlands.KazhdanPatterson
