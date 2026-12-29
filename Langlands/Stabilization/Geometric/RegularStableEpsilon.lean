import Langlands.Stabilization.Geometric.RegularStableProducts
import Langlands.Stabilization.Geometric.LeviProjectionEpsilon

/-! Stable epsilon values on coherent lifts of regular classes. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u w k e r z
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (P : HaarFamily W V) (h : D.CoversRegular)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

/-- Read a table of projected values at the lifts fixed by the normalization. -/
def readLifts (N : B.RegularNormalization) :
    ((∀ i, StableProjection ζ V i) → ℂ) →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ)⁻¹ •
    LinearMap.proj (componentsOf δ)

theorem values_iff {X : Type k} [AddCommGroup X] [Module ℂ X]
    (E : X →ₗ[ℂ] stableTarget B) (Y : X →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ)) :
    P.Values h N hw E Y ↔
      (scaledRead N (basisScale N)).comp E = (readLifts N).comp Y := by
  have eq (x : X) (δ : ζ.RegularStableClass V) :
      P.table h N hw (E x) (componentsOf δ) = Y x (componentsOf δ) ↔
      ((scaledRead N (basisScale N)).comp E) x δ = ((readLifts N).comp Y) x δ := by
    rw [P.table_components]
    change (P.multiplier h N hw δ : ℂ) * stableRead N (E x) δ = _ ↔
      (basisScale N δ : ℂ) * stableRead N (E x) δ =
        (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ)⁻¹ * Y x (componentsOf δ)
    rw [P.multiplier_eq h N hw,Units.val_mul,mul_assoc,eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)]
  constructor
  · intro he
    apply LinearMap.ext
    intro x
    funext δ
    exact (eq x δ).mp (he x _ (joint_components δ))
  · intro he x r hr
    obtain ⟨δ,rfl⟩ := joint_surjective hV r hr
    exact (eq x δ).mpr (congrFun (DFunLike.congr_fun he x) δ)

local instance : DecidableEq V := fun _ _ => Classical.propDecidable _

theorem readLifts_single (δ : ζ.RegularStableClass V) (a : ↥δ.orbits)
    (v : V) (d : (P.projectionTests h v).Q) (b : ∀ i, (P.projectionTests h i).Q) :
    (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ)⁻¹ *
      (regularValues (P.projectionTests h v) d (componentsOf δ v) *
        ∏ i ∈ Finset.univ.erase v, regularValues (P.projectionTests h i) (b i) (componentsOf δ i)) =
    P.stableEvaluation v h ((N.lifts δ).occurs a v) d *
      ∏ i ∈ Finset.univ.erase v, P.stableEvaluation i h ((N.lifts δ).occurs a i) (b i) := by
  let z (i : V) := (ζ.localCharacter i.val ((N.lifts δ).centralOffset i) : ℂ)⁻¹
  have hz : (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ)⁻¹ =
      z v * ∏ i ∈ Finset.univ.erase v, z i := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    simp only [z,Finset.prod_inv_distrib,← Units.coe_prod]
    rfl
  simp only [LinearMap.pi_apply,LinearMap.smul_apply,smul_eq_mul,regularValues,stableEvaluation,
    DistributionBasis.RegularLifts.offset_localPoint,Finset.prod_mul_distrib,hz,z]
  ac_rfl

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (s : Finset V)
    (J : ∀ i, Submodule ℂ (H i)) (b : ∀ i, H i →ₗ[ℂ] (P.projectionTests h i).Q)

set_option maxHeartbeats 900000 in
theorem auxiliary_iff (d : ∀ v : s, J v →ₗ[ℂ] (P.projectionTests h v).Q)
    (E : globalZero p Set.univ J →ₗ[ℂ] stableTarget B) :
    P.Values h N hw E (R.epsilon s J
      (fun v => (regularValues (P.projectionTests h v)).comp (d v))
      (fun i => (regularValues (P.projectionTests h i)).comp (b i))) ↔
    ∀ (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (δ : ζ.RegularStableClass V) (a : ↥δ.orbits),
      (basisScale N δ : ℂ) * stableRead N (E ⟨p f, product_mem (fun i _ => hf i)⟩) δ =
        ∑ v : s, P.stableEvaluation v h ((N.lifts δ).occurs a v) (d v ⟨f v,hf v⟩) *
          ∏ i ∈ Finset.univ.erase v.val,
            P.stableEvaluation i h ((N.lifts δ).occurs a i) (b i (f i)) := by
  rw [P.values_iff]
  have ev (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (δ : ζ.RegularStableClass V) (a : ↥δ.orbits) :
      readLifts N (R.epsilon s J
        (fun v => (regularValues (P.projectionTests h v)).comp (d v))
        (fun i => (regularValues (P.projectionTests h i)).comp (b i))
        ⟨p f,product_mem (fun i _ => hf i)⟩) δ =
      ∑ v : s, P.stableEvaluation v h ((N.lifts δ).occurs a v) (d v ⟨f v,hf v⟩) *
        ∏ i ∈ Finset.univ.erase v.val,
          P.stableEvaluation i h ((N.lifts δ).occurs a i) (b i (f i)) := by
    rw [funext (R.epsilon_product _ _ _ _ f hf)]
    simp only [readLifts,LinearMap.pi_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply,LinearMap.comp_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact P.readLifts_single h N δ a v (d v ⟨f v,hf v⟩) (fun i => b i (f i))
  constructor
  · intro he f hf δ a
    exact (congrFun (DFunLike.congr_fun he ⟨p f,product_mem (fun i _ => hf i)⟩) δ).trans
      (ev f hf δ a)
  · intro he
    apply ProductEvaluation.ext_products
    intro f hf
    funext δ
    obtain ⟨a,ha⟩ := δ.nonempty
    exact (he f (fun i => hf i trivial) δ ⟨a,ha⟩).trans
      (ev f (fun i => hf i trivial) δ ⟨a,ha⟩).symm

variable {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))

set_option maxHeartbeats 1000000 in
include hk in
theorem principal_iff
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ]
      (P.projectionTests h v).Q)
    (E : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] stableTarget B) :
    P.Values h N hw E (R.unstableEpsilon s J
      (fun i => (regularValues (P.projectionTests h i)).comp (b i)) σ q
      (fun v => (regularValues (P.projectionTests h v)).comp (d v))) ↔
    ∀ (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f)
      (δ : ζ.RegularStableClass V) (a : ↥δ.orbits),
      (basisScale N δ : ℂ) * stableRead N (E ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩) δ =
        ∑ v : s, if hv : σ v (f v) = 0 then
          P.stableEvaluation v h ((N.lifts δ).occurs a v) (d v ⟨f v,hf v,hv⟩) *
            ∏ i ∈ Finset.univ.erase v.val,
              P.stableEvaluation i h ((N.lifts δ).occurs a i) (b i (f i))
        else 0 := by
  rw [P.values_iff]
  have ker (i : V) : LinearMap.ker (σ i) ≤
      LinearMap.ker ((regularValues (P.projectionTests h i)).comp (b i)) := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp (hk i hx),map_zero]
  have ev (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f)
      (δ : ζ.RegularStableClass V) (a : ↥δ.orbits) :
      readLifts N (R.unstableEpsilon s J
        (fun i => (regularValues (P.projectionTests h i)).comp (b i)) σ q
        (fun v => (regularValues (P.projectionTests h v)).comp (d v))
        ⟨p f,unstableProduct_mem J σ q hq f hf hu⟩) δ =
      ∑ v : s, if hv : σ v (f v) = 0 then
        P.stableEvaluation v h ((N.lifts δ).occurs a v) (d v ⟨f v,hf v,hv⟩) *
          ∏ i ∈ Finset.univ.erase v.val,
            P.stableEvaluation i h ((N.lifts δ).occurs a i) (b i (f i))
      else 0 := by
    rw [funext (R.unstableEpsilon_product s J _ σ q hq _ ker f hf hu)]
    simp only [readLifts,LinearMap.pi_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply,LinearMap.comp_apply,epsilonFormula,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : σ v (f v) = 0
    · have hm : f v ∈ J v ⊓ LinearMap.ker (σ v) := ⟨hf v,hv⟩
      rw [dite_eq_left hm,dite_eq_left hv]
      exact P.readLifts_single h N δ a v (d v ⟨f v,hm⟩) (fun i => b i (f i))
    · have hm : f v ∉ J v ⊓ LinearMap.ker (σ v) := fun ht => hv ht.2
      rw [dite_eq_right hm,dite_eq_right hv,mul_zero]
  constructor
  · intro he f hf hu δ a
    exact (congrFun (DFunLike.congr_fun he ⟨p f,unstableProduct_mem J σ q hq f hf hu⟩) δ).trans
      (ev f hf hu δ a)
  · intro he
    apply unstable_ext J σ q hq
    intro f hf hu
    funext δ
    obtain ⟨a,ha⟩ := δ.nonempty
    exact (he f hf hu δ ⟨a,ha⟩).trans (ev f hf hu δ ⟨a,ha⟩).symm

end Langlands.Stabilization.Geometric.HaarFamily
