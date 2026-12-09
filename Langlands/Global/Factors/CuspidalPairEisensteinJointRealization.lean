import Langlands.Automorphic.CuspidalWhittaker.PlaceWhittaker
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealization
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Automorphic.CuspidalPlaceTensorDecomposition
import Langlands.Global.ArchimedeanLocalBlock
import Langlands.Global.ArchimedeanPlaceRestriction
import Langlands.Global.Factors.CuspidalPairEisensteinSeries
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection
import Langlands.Global.RankinSelberg.ArchimedeanPlaces

/-!
# The joint realization of a pair of cusp forms at the infinite places

A pair of cusp forms `φ₀`, `φ₁` on `GL_{r+1}` and `GL_{t+1}` over a number field, written through
block models of their local components at every infinite place, is realized jointly in the Levi
variables of the two-block shape `blockShape r t` at all infinite places by
`m ↦ φ₀(ι_∞((m_{i,0})_i)) φ₁(ι_∞((m_{i,1})_i))`, where `ι_∞` places a family of archimedean
components into the adelic group with identity finite component (`cuspidalJointRealization`).
`isJointRealization_cuspidalJoint` shows that this map is a joint Levi realization.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear BlockUniformGrowth Stages

section Closure

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

theorem isLeviRealization_zero : IsLeviRealization (0 : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) := by
  refine ⟨fun _ => isLeviSmooth_zero, fun _ _ _ => rfl, fun i X v m => ?_⟩
  have h := rightDerivative_smul (f := (0 : Langlands.GeneralLinear (B.size i) F → ℂ))
    contMDiff_const (0 : ℂ) X
  simp only [zero_smul] at h
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  exact (congrFun h (m i)).symm

theorem IsLeviRealization.add {ρ₁ ρ₂ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    (h₁ : IsLeviRealization ρ₁) (h₂ : IsLeviRealization ρ₂) : IsLeviRealization (ρ₁ + ρ₂) := by
  refine ⟨fun v => (h₁.1 v).add (h₂.1 v), fun q v m => ?_, fun i X v m => ?_⟩
  · simp only [LinearMap.add_apply, Pi.add_apply, h₁.2.1, h₂.2.1]
  · simp only [LinearMap.add_apply, Pi.add_apply, h₁.2.2, h₂.2.2]
    have h := rightDerivative_add ((h₁.1 (PiTensorProduct.tprod ℂ v)).contMDiff_update m i)
      ((h₂.1 (PiTensorProduct.tprod ℂ v)).contMDiff_update m i) X
    exact (congrFun h (m i)).symm

theorem IsLeviRealization.smul {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    (h : IsLeviRealization ρ) (c : ℂ) : IsLeviRealization (c • ρ) := by
  refine ⟨fun v => (h.1 v).smul c, fun q v m => ?_, fun i X v m => ?_⟩
  · simp only [LinearMap.smul_apply, Pi.smul_apply, h.2.1]
  · simp only [LinearMap.smul_apply, Pi.smul_apply, h.2.2]
    have h' := rightDerivative_smul ((h.1 (PiTensorProduct.tprod ℂ v)).contMDiff_update m i) c X
    exact (congrFun h' (m i)).symm

end Closure

section Product

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {B : BlockShape N} {π : Blocks 𝕜 B}

/-- The realization of the Levi coefficients by products of block maps:
`⊗_b v_b ↦ (m ↦ ∏_b f_b(v_b)(m_b))`. -/
def productRealization
    (f : ∀ b, (π b).KFinite →ₗ[ℂ] (Langlands.GeneralLinear (B.size b) 𝕜 → ℂ)) :
    LeviCoefficients π →ₗ[ℂ] (B.Levi 𝕜 → ℂ) :=
  LinearMap.pi fun m =>
    Langlands.FiniteTensor.productFunctional fun b => (LinearMap.proj (m b)).comp (f b)

theorem productRealization_tprod
    (f : ∀ b, (π b).KFinite →ₗ[ℂ] (Langlands.GeneralLinear (B.size b) 𝕜 → ℂ))
    (v : ∀ b, (π b).KFinite) :
    productRealization f (PiTensorProduct.tprod ℂ v) = fun m => ∏ b, f b (v b) (m b) := by
  funext m
  simp [productRealization, Langlands.FiniteTensor.productFunctional_tprod]

/-- Block maps that are smooth and commute with compact translations and with right
derivatives give a Levi realization. -/
theorem isLeviRealization_productRealization
    (f : ∀ b, (π b).KFinite →ₗ[ℂ] (Langlands.GeneralLinear (B.size b) 𝕜 → ℂ))
    (hs : ∀ b u, ContMDiff (matrixModel 𝕜 (B.size b)) 𝓘(ℝ, ℂ) ∞ (f b u))
    (hk : ∀ b (k : Matrix.unitaryGroup (Fin (B.size b)) 𝕜) u g,
      f b ((π b).gkRep k u) g = f b u (g * Unitary.toUnits k))
    (hd : ∀ b X u g, f b (blockDerivative (π b) X u) g =
      rightDerivative (matrixModel 𝕜 (B.size b)) X (f b u) g) :
    IsLeviRealization (productRealization f) := by
  refine ⟨fun v => ?_, fun q v m => ?_, fun b X v m => ?_⟩
  · induction v using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, productRealization_tprod]
      exact (isLeviSmooth_prod B _ fun b => hs b (v b)).smul c
    | add v w hv hw => rw [map_add]; exact hv.add hw
  · induction v using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, PiTensorProduct.map_tprod, productRealization_tprod, Pi.smul_apply,
        hk, Pi.mul_apply]
    | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]
  · simp only [productRealization_tprod]
    have hrw : (fun a : Langlands.GeneralLinear (B.size b) 𝕜 =>
        ∏ j, f j (v j) (Function.update m b a j)) =
        (∏ j ∈ Finset.univ.erase b, f j (v j) (m j)) • f b (v b) := by
      funext a
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), Function.update_self, Pi.smul_apply,
        smul_eq_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrw, rightDerivative_smul (hs b (v b))]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), Function.update_self, Pi.smul_apply,
      smul_eq_mul, hd]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end Product

section JointReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

omit [Fintype ι] in
theorem slotRealization_zero (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι)
    (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B) :
    slotRealization Θ i 0 w m = 0 := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp [slotRealization_apply]

omit [Fintype ι] in
theorem slotRealization_add (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι)
    (c c' : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B) :
    slotRealization Θ i (c + c') w m = slotRealization Θ i c w m + slotRealization Θ i c' w m := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp [slotRealization_apply, TensorProduct.add_tmul]

omit [Fintype ι] in
theorem slotRealization_update_add (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ))
    {i j : ι} (hji : j ≠ i) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B)
    (y z : LeviCoefficients (π j)) :
    slotRealization Θ i c (Function.update w j (y + z)) m =
      slotRealization Θ i c (Function.update w j y) m +
        slotRealization Θ i c (Function.update w j z) m := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp only [slotRealization_apply, LinearMap.add_apply, Pi.add_apply]
  rw [Function.update_comm hji, Function.update_comm hji, Function.update_comm hji,
    MultilinearMap.map_update_add, TensorProduct.tmul_add, map_add, Pi.add_apply]

omit [Fintype ι] in
theorem slotRealization_update_smul (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ))
    {i j : ι} (hji : j ≠ i) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B)
    (r : ℂ) (y : LeviCoefficients (π j)) :
    slotRealization Θ i c (Function.update w j (r • y)) m =
      r • slotRealization Θ i c (Function.update w j y) m := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp only [slotRealization_apply, LinearMap.smul_apply, Pi.smul_apply]
  rw [Function.update_comm hji, Function.update_comm hji,
    MultilinearMap.map_update_smul, TensorProduct.tmul_smul, map_smul, Pi.smul_apply]

/-- It suffices to check the slot laws when every fixed coefficient vector is a pure tensor. -/
theorem isJointRealization_of_tprod {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (h : ∀ (i : ι) (c : W) (x : ∀ j, ∀ b, ((π j) b).KFinite) (m : JointLevi 𝕜 B),
      IsLeviRealization (slotRealization Θ i c (fun j => PiTensorProduct.tprod ℂ (x j)) m)) :
    IsJointRealization Θ := by
  intro i c w m
  suffices H : ∀ s : Finset ι, ∀ w : ∀ j, LeviCoefficients (π j),
      (∀ j ∉ s, ∃ x, w j = PiTensorProduct.tprod ℂ x) →
        IsLeviRealization (slotRealization Θ i c w m) from
    H Finset.univ w fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    choose x hx using fun j => hw j (Finset.notMem_empty j)
    have hw' : w = fun j => PiTensorProduct.tprod ℂ (x j) := funext hx
    subst hw'
    exact h i c x m
  | insert j s hj ih =>
    intro w hw
    by_cases hji : j = i
    · subst hji
      rw [slotRealization_congr Θ j c (w' := Function.update w j (PiTensorProduct.tprod ℂ 0))
        (m' := m) (fun k hk => (Function.update_of_ne hk _ _).symm) (fun _ _ => rfl)]
      refine ih _ fun k hk => ?_
      by_cases hkj : k = j
      · subst hkj
        exact ⟨0, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hkj]
        exact hw k (by simp [hkj, hk])
    · have key : ∀ y : LeviCoefficients (π j),
          IsLeviRealization (slotRealization Θ i c (Function.update w j y) m) := by
        intro y
        induction y using PiTensorProduct.induction_on with
        | smul_tprod r x =>
          rw [slotRealization_update_smul Θ hji]
          refine (ih _ fun k hk => ?_).smul r
          by_cases hkj : k = j
          · subst hkj
            exact ⟨x, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hkj]
            exact hw k (by simp [hkj, hk])
        | add y z hy hz =>
          rw [slotRealization_update_add Θ hji]
          exact hy.add hz
      simpa using key (w j)

end JointReduction

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL RankinSelbergGlobal

open private conjugateDirection lieInclusion rightDerivative_slice from
  Langlands.Global.ArchimedeanLocalBlock

universe u

open scoped Classical

variable {F : Type u} [Field F] [NumberField F]

/-- The local field at an indexed infinite place: `ℝ` at real and `ℂ` at complex places. -/
abbrev placeField {K : Type u} [Field K] :
    {v : InfinitePlace K // v.IsReal} ⊕ {v : InfinitePlace K // v.IsComplex} → Type
  | .inl _ => ℝ
  | .inr _ => ℂ

set_option synthInstance.checkSynthOrder false in
instance placeFieldRCLike {K : Type u} [Field K]
    (i : {v : InfinitePlace K // v.IsReal} ⊕ {v : InfinitePlace K // v.IsComplex}) :
    RCLike (placeField i) := by
  cases i <;> exact inferInstance

/-- The place model of an indexed infinite place. -/
def placeModel : (i : Index F) → ArchimedeanPlaceModel F (placeField i)
  | .inl v => .ofIsReal v.2
  | .inr v => .ofIsComplex v.2

/-- All infinite components assembled into one adele with identity finite component. -/
def jointInclusion (n : ℕ) :
    (∀ i : Index F, Langlands.GeneralLinear n (placeField i)) →* AdelicGL F n :=
  (AdelicGL.ofInfinite F n).toMonoidHom.comp ((archimedeanGLCoordinates F n).symm.toMonoidHom.comp
    ((placeGL F n).comp
      ((MonoidHom.pi fun v : {v : InfinitePlace F // v.IsReal} =>
          Pi.evalMonoidHom (fun i : Index F => Langlands.GeneralLinear n (placeField i)) (.inl v)).prod
        (MonoidHom.pi fun v : {v : InfinitePlace F // v.IsComplex} =>
          Pi.evalMonoidHom (fun i : Index F => Langlands.GeneralLinear n (placeField i)) (.inr v)))))

theorem infinite_jointInclusion_apply (n : ℕ)
    (x : ∀ i : Index F, Langlands.GeneralLinear n (placeField i)) (j k : Fin n) :
    AdelicGL.infinite F n (jointInclusion n x) j k =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (fun v => (x (.inl v) : Matrix (Fin n) (Fin n) ℝ) j k,
          fun v => (x (.inr v) : Matrix (Fin n) (Fin n) ℂ) j k) := by
  change AdelicGL.infinite F n (AdelicGL.ofInfinite F n _) j k = _
  rw [AdelicGL.infinite_ofInfinite]
  rfl

@[simp] theorem finite_jointInclusion (n : ℕ)
    (x : ∀ i : Index F, Langlands.GeneralLinear n (placeField i)) :
    AdelicGL.finite F n (jointInclusion n x) = 1 :=
  AdelicGL.finite_ofInfinite F n _

/-- The component of the joint inclusion at an indexed place is the entry at that place. -/
@[simp] theorem component_jointInclusion (n : ℕ)
    (x : ∀ i : Index F, Langlands.GeneralLinear n (placeField i)) (i : Index F) :
    (placeModel i).component (jointInclusion n x) = x i := by
  apply Matrix.GeneralLinearGroup.ext
  intro j k
  change (placeModel i).ringEquiv
    (AdelicGL.infinite F n (jointInclusion n x) j k (placeModel i).place) = x i j k
  rw [infinite_jointInclusion_apply]
  cases i with
  | inl v =>
    change InfinitePlace.Completion.ringEquivRealOfIsReal v.2 ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _ v.1) = _
    rw [infiniteAdeleCoordinates_symm_real F _ v.1 v.2, RingEquiv.apply_symm_apply]
  | inr v =>
    change InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _ v.1) = _
    rw [infiniteAdeleCoordinates_symm_complex F _ v.1 v.2, RingEquiv.apply_symm_apply]

/-- A single entry is the inclusion at its place. -/
theorem jointInclusion_mulSingle (n : ℕ) (i : Index F)
    (g : Langlands.GeneralLinear n (placeField i)) :
    jointInclusion n (Pi.mulSingle i g) = (placeModel i).inclusion n g := by
  cases i with
  | inl v =>
    change AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm (placeGL F n _)) =
      AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm
        (placeGL F n (Pi.mulSingle v g, 1)))
    congr 3
    apply Prod.ext
    · funext w
      change (Pi.mulSingle (.inl v) g : ∀ i : Index F, Langlands.GeneralLinear n (placeField i))
        (.inl w) = (Pi.mulSingle v g : _ → Langlands.GeneralLinear n ℝ) w
      by_cases h : w = v
      · subst w
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne h), Pi.mulSingle_eq_of_ne h]
    · funext w
      change (Pi.mulSingle (.inl v) g : ∀ i : Index F, Langlands.GeneralLinear n (placeField i))
        (.inr w) = 1
      rw [Pi.mulSingle_eq_of_ne (by simp)]
  | inr v =>
    change AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm (placeGL F n _)) =
      AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm
        (placeGL F n (1, Pi.mulSingle v g)))
    congr 3
    apply Prod.ext
    · funext w
      change (Pi.mulSingle (.inr v) g : ∀ i : Index F, Langlands.GeneralLinear n (placeField i))
        (.inl w) = 1
      rw [Pi.mulSingle_eq_of_ne (by simp)]
    · funext w
      change (Pi.mulSingle (.inr v) g : ∀ i : Index F, Langlands.GeneralLinear n (placeField i))
        (.inr w) = (Pi.mulSingle v g : _ → Langlands.GeneralLinear n ℂ) w
      by_cases h : w = v
      · subst w
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne h), Pi.mulSingle_eq_of_ne h]

/-- The assembly after replacing the entry at `i` by `a` is the inclusion of `a` at `i` times
the assembly after resetting the entry at `i` to `1`. -/
theorem jointInclusion_update (n : ℕ)
    (x : ∀ i : Index F, Langlands.GeneralLinear n (placeField i)) (i : Index F)
    (a : Langlands.GeneralLinear n (placeField i)) :
    jointInclusion n (Function.update x i a) =
      (placeModel i).inclusion n a * jointInclusion n (Function.update x i 1) := by
  rw [← jointInclusion_mulSingle, ← map_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

omit [NumberField F] in
/-- Archimedean matrices are determined by their matrices at all real and complex places. -/
theorem archimedeanMatrix_ext {n : ℕ} {Z Z' : ArchimedeanMatrix F n}
    (h₁ : ∀ u, (realPlaceScalarProjection F u).mapMatrix Z =
      (realPlaceScalarProjection F u).mapMatrix Z')
    (h₂ : ∀ u, (complexPlaceScalarProjection F u).mapMatrix Z =
      (complexPlaceScalarProjection F u).mapMatrix Z') : Z = Z' :=
  Langlands.Automorphic.CuspidalWhittaker.archimedeanMatrix_ext h₁ h₂

/-- Conjugating a direction supported at one place by an element whose component at that place is
the identity does not change the direction. -/
theorem conjugateDirection_eq_self {n : ℕ} (i : Index F) (a : AdelicGL F n)
    (ha : (placeModel i).component a = 1) (X : Matrix (Fin n) (Fin n) (placeField i)) :
    conjugateDirection (AdelicGL.infinite F n a) (lieInclusion (placeModel i) X) =
      lieInclusion (placeModel i) X := by
  apply (realLieAlgebraToMatrix F n).injective
  rw [conjugateDirection, LinearEquiv.apply_symm_apply]
  set A := archimedeanGLCoordinates F n (AdelicGL.infinite F n a) with hAdef
  cases i with
  | inl w =>
    have hA : (realPlaceScalarProjection F w).mapMatrix A.val = 1 := by
      ext j k
      exact congrArg (fun g : Langlands.GeneralLinear n ℝ => (g : Matrix (Fin n) (Fin n) ℝ) j k) ha
    have hA' : (realPlaceScalarProjection F w).mapMatrix A.inv = 1 := by
      have h := congrArg (realPlaceScalarProjection F w).mapMatrix A.inv_val
      rwa [map_mul, hA, mul_one, map_one] at h
    refine archimedeanMatrix_ext (fun u => ?_) (fun u => ?_)
    · rw [map_mul, map_mul]
      change _ * realPlaceLieProjection F n u (realPlaceLieInclusion F n w X) * _ =
        realPlaceLieProjection F n u (realPlaceLieInclusion F n w X)
      rw [realProjection_realInclusion]
      by_cases h : u = w
      · subst h
        rw [hA, hA', one_mul, mul_one]
      · simp [Pi.single_eq_of_ne h]
    · rw [map_mul, map_mul]
      change _ * complexPlaceLieProjection F n u (realPlaceLieInclusion F n w X) * _ =
        complexPlaceLieProjection F n u (realPlaceLieInclusion F n w X)
      simp
  | inr w =>
    have hA : (complexPlaceScalarProjection F w).mapMatrix A.val = 1 := by
      ext j k
      exact congrArg (fun g : Langlands.GeneralLinear n ℂ => (g : Matrix (Fin n) (Fin n) ℂ) j k) ha
    have hA' : (complexPlaceScalarProjection F w).mapMatrix A.inv = 1 := by
      have h := congrArg (complexPlaceScalarProjection F w).mapMatrix A.inv_val
      rwa [map_mul, hA, mul_one, map_one] at h
    refine archimedeanMatrix_ext (fun u => ?_) (fun u => ?_)
    · rw [map_mul, map_mul]
      change _ * realPlaceLieProjection F n u (complexPlaceLieInclusion F n w X) * _ =
        realPlaceLieProjection F n u (complexPlaceLieInclusion F n w X)
      simp
    · rw [map_mul, map_mul]
      change _ * complexPlaceLieProjection F n u (complexPlaceLieInclusion F n w X) * _ =
        complexPlaceLieProjection F n u (complexPlaceLieInclusion F n w X)
      rw [complexProjection_complexInclusion]
      by_cases h : u = w
      · subst h
        rw [hA, hA', one_mul, mul_one]
      · simp [Pi.single_eq_of_ne h]

/-- The unitary group over the field of an indexed place is the compact group of that place. -/
def compactCast {n : ℕ} : (i : Index F) →
    Matrix.unitaryGroup (Fin n) (placeField i) →* Compact n i
  | .inl _ => MonoidHom.id _
  | .inr _ => MonoidHom.id _

/-- The complexified matrix Lie algebra over the field of an indexed place is the Lie algebra of
that place. -/
def lieCast {n : ℕ} : (i : Index F) →
    (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) (placeField i)) →ₗ⁅ℂ⁆ Lie n i
  | .inl _ => LieHom.id
  | .inr _ => LieHom.id

/-- A unitary element inserted at its place is the corresponding element of the standard
infinite compact subgroup. -/
theorem inclusion_toUnits {n : ℕ} (i : Index F) (k : Matrix.unitaryGroup (Fin n) (placeField i)) :
    (placeModel i).inclusion n (Unitary.toUnits k) =
      AdelicGL.ofInfinite F n (compactInclusion n i (compactCast i k)).val := by
  cases i with
  | inl w =>
    change AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm
      (realPlaceGL F n w (Unitary.toUnits k))) = _
    rw [realPlaceGL_unitary, ContinuousMulEquiv.symm_apply_apply]
    rfl
  | inr w =>
    change AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm
      (complexPlaceGL F n w (Unitary.toUnits k))) = _
    rw [complexPlaceGL_unitary, ContinuousMulEquiv.symm_apply_apply]
    rfl

/-- The direction `1 ⊗ X` at an indexed place is the complexified direction of `X` at that
place. -/
theorem lieInclusion_lieCast {n : ℕ} (i : Index F) (X : Matrix (Fin n) (Fin n) (placeField i)) :
    InfinitePlaceFamily.lieInclusion n i (lieCast i (1 ⊗ₜ X)) =
      complexify F n (lieInclusion (placeModel i) X) := by
  cases i <;> rfl

/-- Evaluation of realized vectors at an adelic point. -/
def realizationEval {n : ℕ} (S : OperatorRealization F n) (x : AdelicGL F n) :
    S.Space →ₗ[ℂ] ℂ where
  toFun v := ContinuousRationalFunctions.evaluate F n (S.toContinuous v) x
  map_add' v w := by simp only [map_add]; rfl
  map_smul' c v := by simp only [map_smul]; rfl

/-- The functions of the entry at the place `i` obtained by evaluating realized vectors at the
joint inclusion of `y` with its entry at `i` replaced. -/
def placeSlot {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) :
    S.Space →ₗ[ℂ] (Langlands.GeneralLinear n (placeField i) → ℂ) :=
  LinearMap.pi fun g => realizationEval S (jointInclusion n (Function.update y i g))

theorem placeSlot_apply {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) (v : S.Space)
    (g : Langlands.GeneralLinear n (placeField i)) :
    placeSlot S i y v g = ContinuousRationalFunctions.evaluate F n (S.toContinuous v)
      (jointInclusion n (Function.update y i g)) := rfl

theorem placeSlot_eq_slice {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) (v : S.Space) :
    placeSlot S i y v =
      (placeModel i).realizationSlice S v (jointInclusion n (Function.update y i 1)) := by
  funext g
  rw [placeSlot_apply, jointInclusion_update]
  rfl

theorem contMDiff_placeSlot {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) (v : S.Space) :
    ContMDiff (matrixModel (placeField i) n) 𝓘(ℝ, ℂ) ∞ (placeSlot S i y v) := by
  rw [placeSlot_eq_slice]
  exact ((placeModel i).placeBlock S).smooth _
    ((placeModel i).realizationSlice_mem_placeBlock S v _)

theorem placeSlot_compact {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) (v : S.Space)
    (k : Matrix.unitaryGroup (Fin n) (placeField i)) (g : Langlands.GeneralLinear n (placeField i)) :
    placeSlot S i y (S.placeCompactFamily i (compactCast i k) v) g =
      placeSlot S i y v (g * Unitary.toUnits k) := by
  have hfun : Function.update y i g * Pi.mulSingle i (Unitary.toUnits k) =
      Function.update y i (g * Unitary.toUnits k) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]
  have hJ := (map_mul (jointInclusion n) (Function.update y i g)
    (Pi.mulSingle i (Unitary.toUnits k))).symm.trans (congrArg (jointInclusion n) hfun)
  have hincl : AdelicGL.ofInfinite F n (compactInclusion n i (compactCast i k)).val =
      jointInclusion n (Pi.mulSingle i (Unitary.toUnits k)) :=
    (inclusion_toUnits i k).symm.trans (jointInclusion_mulSingle n i _).symm
  exact congrArg (ContinuousRationalFunctions.evaluate F n (S.toContinuous v))
    ((congrArg (jointInclusion n (Function.update y i g) * ·) hincl).trans hJ)

theorem rightDerivative_placeSlot {n : ℕ} (S : OperatorRealization F n) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear n (placeField j)) (v : S.Space)
    (X : Matrix (Fin n) (Fin n) (placeField i)) :
    rightDerivative (matrixModel (placeField i) n) X (placeSlot S i y v) =
      placeSlot S i y (S.placeLieFamily i (lieCast i (1 ⊗ₜ X)) v) := by
  have h := rightDerivative_slice (placeModel i) S v (jointInclusion n (Function.update y i 1)) X
  have hc := conjugateDirection_eq_self i (jointInclusion n (Function.update y i 1))
    (by rw [component_jointInclusion]; simp) X
  rw [placeSlot_eq_slice S i y v, placeSlot_eq_slice S i y]
  refine h.trans (congrArg (fun w => (placeModel i).realizationSlice S w
    (jointInclusion n (Function.update y i 1)))
    ((congrArg (fun Y => S.envelopingAction (envelopingGenerator F n (complexify F n Y)) v)
      hc).trans ?_))
  exact (congrArg (fun Z => S.complexLieAction Z v) (lieInclusion_lieCast i X)).symm

/-! ### Cusp forms written through block models -/

/-- A block at the place `i` models the chosen source subspace through the linear isomorphism `e`:
`e` intertwines the compact actions and the complexified Lie actions. -/
def IsBlockModel {n : ℕ} {S : OperatorRealization F n} (D : S.PlaceDensityModels) (i : Index F)
    (ρ : Block (placeField i) n) (e : ρ.KFinite ≃ₗ[ℂ] D.subspace i) : Prop :=
  (∀ k v, e (ρ.gkRep k v) = D.sourceCompact i (compactCast i k) (e v)) ∧
    ∀ Z v, e (ρ.gkLie Z v) = D.sourceLie i (lieCast i Z) (e v)

section BlockTensor

variable [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)
  {ρ : ∀ i : Index F, Block (placeField i) (r + 1)}
  (e : ∀ i, (ρ i).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)

/-- The cusp forms of `T` as the tensor product of the finite part with the block models at all
infinite places. -/
def blockTensorEquiv :
    T.finiteInfiniteDecomposition.finite.toSubmodule ⊗[ℂ] (⨂[ℂ] i, (ρ i).KFinite) ≃ₗ[ℂ]
      T.Space :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _) (PiTensorProduct.congr e)).trans
    T.allPlaceTensorEquiv

theorem blockTensorEquiv_tmul_tprod (a : T.finiteInfiniteDecomposition.finite.toSubmodule)
    (x : ∀ i, (ρ i).KFinite) :
    blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ x) =
      T.allPlaceTensorEquiv (a ⊗ₜ PiTensorProduct.tprod ℂ fun i => e i (x i)) := by
  simp [blockTensorEquiv, PiTensorProduct.congr_tprod]

variable {T e}

theorem blockTensorEquiv_compact
    (he : ∀ i, IsBlockModel T.placeDensityModels i (ρ i) (e i))
    (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ i, (ρ i).KFinite) (i : Index F)
    (k : Matrix.unitaryGroup (Fin (r + 1)) (placeField i)) (u : (ρ i).KFinite) :
    blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i ((ρ i).gkRep k u))) =
      T.realization.placeCompactFamily i (compactCast i k)
        (blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i u))) := by
  refine (blockTensorEquiv_tmul_tprod T e a _).trans
    ((OperatorRealization.PlaceDensityModels.fullTensorEquiv_compact _ _ _ _ _ _ i _ a _ _
      (fun j hj => ?_) ?_).trans
      (congrArg (T.realization.placeCompactFamily i (compactCast i k))
        (blockTensorEquiv_tmul_tprod T e a _).symm))
  · simp only [Function.update_of_ne hj]
  · simp only [Function.update_self]
    exact (he i).1 k u

theorem blockTensorEquiv_lie
    (he : ∀ i, IsBlockModel T.placeDensityModels i (ρ i) (e i))
    (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ i, (ρ i).KFinite) (i : Index F)
    (Z : ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) (placeField i)) (u : (ρ i).KFinite) :
    blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i ((ρ i).gkLie Z u))) =
      T.realization.placeLieFamily i (lieCast i Z)
        (blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i u))) := by
  refine (blockTensorEquiv_tmul_tprod T e a _).trans
    ((OperatorRealization.PlaceDensityModels.fullTensorEquiv_lie _ _ _ _ _ _ i _ a _ _
      (fun j hj => ?_) ?_).trans
      (congrArg (T.realization.placeLieFamily i (lieCast i Z))
        (blockTensorEquiv_tmul_tprod T e a _).symm))
  · simp only [Function.update_of_ne hj]
  · simp only [Function.update_self]
    exact (he i).2 Z u

variable (T e)

/-- The functions of the entry at the place `i` obtained from the cusp form with finite part `a`
and block vectors `x` at the other places, evaluated at the joint inclusion of `y` with its entry
at `i` replaced. -/
def cuspSlot (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j, (ρ j).KFinite)
    (i : Index F) (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j)) :
    (ρ i).KFinite →ₗ[ℂ] (Langlands.GeneralLinear (r + 1) (placeField i) → ℂ) :=
  (placeSlot T.realization i y).comp ((blockTensorEquiv T e).toLinearMap.comp
    ((TensorProduct.mk ℂ _ _ a).comp ((PiTensorProduct.tprod ℂ).toLinearMap x i)))

theorem cuspSlot_apply (a : T.finiteInfiniteDecomposition.finite.toSubmodule)
    (x : ∀ j, (ρ j).KFinite) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j)) (u : (ρ i).KFinite) :
    cuspSlot T e a x i y u = placeSlot T.realization i y
      (blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i u))) := by
  simp [cuspSlot, MultilinearMap.toLinearMap_apply]

variable {T e}

theorem contMDiff_cuspSlot (a : T.finiteInfiniteDecomposition.finite.toSubmodule)
    (x : ∀ j, (ρ j).KFinite) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j)) (u : (ρ i).KFinite) :
    ContMDiff (matrixModel (placeField i) (r + 1)) 𝓘(ℝ, ℂ) ∞ (cuspSlot T e a x i y u) := by
  rw [cuspSlot_apply]
  exact contMDiff_placeSlot _ _ _ _

theorem cuspSlot_compact (he : ∀ i, IsBlockModel T.placeDensityModels i (ρ i) (e i))
    (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j, (ρ j).KFinite) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j))
    (k : Matrix.unitaryGroup (Fin (r + 1)) (placeField i)) (u : (ρ i).KFinite)
    (g : Langlands.GeneralLinear (r + 1) (placeField i)) :
    cuspSlot T e a x i y ((ρ i).gkRep k u) g = cuspSlot T e a x i y u (g * Unitary.toUnits k) := by
  refine (congrFun (cuspSlot_apply T e a x i y _) g).trans
    ((congrFun (congrArg (placeSlot T.realization i y) (blockTensorEquiv_compact he a x i k u))
      g).trans ?_)
  exact (placeSlot_compact _ _ _ _ _ _).trans (congrFun (cuspSlot_apply T e a x i y u) _).symm

theorem cuspSlot_derivative (he : ∀ i, IsBlockModel T.placeDensityModels i (ρ i) (e i))
    (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j, (ρ j).KFinite) (i : Index F)
    (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j))
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) (placeField i)) (u : (ρ i).KFinite)
    (g : Langlands.GeneralLinear (r + 1) (placeField i)) :
    cuspSlot T e a x i y (BlockUniformGrowth.blockDerivative (ρ i) X u) g =
      rightDerivative (matrixModel (placeField i) (r + 1)) X (cuspSlot T e a x i y u) g := by
  refine (congrFun (cuspSlot_apply T e a x i y _) g).trans
    ((congrFun (congrArg (placeSlot T.realization i y) (blockTensorEquiv_lie he a x i _ u))
      g).trans ?_)
  refine (congrFun (rightDerivative_placeSlot _ _ _ _ X) g).symm.trans ?_
  exact congrFun (congrArg (rightDerivative (matrixModel (placeField i) (r + 1)) X)
    (cuspSlot_apply T e a x i y u).symm) g

end BlockTensor

/-! ### The joint realization of a pair of cusp forms -/

section Joint

local instance jointRationalGroup {n : ℕ} : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance jointContinuousGroup {n : ℕ} : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance jointSmoothGroup {n : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance jointFormsGroup {n : ℕ} : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance jointStableGroup {n : ℕ} : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
local instance jointSpaceGroup {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
local instance jointFiniteGroup {n : ℕ} (S : OperatorRealization F n)
    (A : Subrepresentation S.finiteRepresentation) : AddCommGroup A.toSubmodule :=
  Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ} (T₀ : CuspidalOperatorRealization F r)
  (T₁ : CuspidalOperatorRealization F t)
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T₀.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] T₁.placeDensityModels.subspace i)

/-- The tensor product of the finite parts of a pair of cusp forms. -/
abbrev PairFinite :=
  T₀.finiteInfiniteDecomposition.finite.toSubmodule ⊗[ℂ]
    T₁.finiteInfiniteDecomposition.finite.toSubmodule

/-- Regrouping the joint coefficients into one factor for each of the two cusp forms. -/
def pairRegroup :
    JointCoefficients (PairFinite T₀ T₁) π ≃ₗ[ℂ]
      (T₀.finiteInfiniteDecomposition.finite.toSubmodule ⊗[ℂ]
          (⨂[ℂ] i, (π i (0 : Fin 2)).KFinite)) ⊗[ℂ]
        (T₁.finiteInfiniteDecomposition.finite.toSubmodule ⊗[ℂ]
          (⨂[ℂ] i, (π i (1 : Fin 2)).KFinite)) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _)
    ((Semilocal.pairInterchange fun i (b : Fin 2) => (π i b).KFinite).trans
      (FiniteTensor.binaryLinearEquiv ℂ fun b : Fin 2 => ⨂[ℂ] i, (π i b).KFinite))).trans
    (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _)

theorem pairRegroup_tmul_tprod (a₀ : T₀.finiteInfiniteDecomposition.finite.toSubmodule)
    (a₁ : T₁.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ i (b : Fin 2), (π i b).KFinite) :
    pairRegroup T₀ T₁ ((a₀ ⊗ₜ a₁) ⊗ₜ PiTensorProduct.tprod ℂ fun i => PiTensorProduct.tprod ℂ (x i)) =
      (a₀ ⊗ₜ PiTensorProduct.tprod ℂ fun i => x i 0) ⊗ₜ
        (a₁ ⊗ₜ PiTensorProduct.tprod ℂ fun i => x i 1) := by
  refine (congrArg (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _) ?_).trans
    (TensorProduct.tensorTensorTensorComm_tmul _ _ _ _ _)
  refine (TensorProduct.congr_tmul _ _ _ _).trans (congrArg _ ?_)
  exact (congrArg (FiniteTensor.binaryLinearEquiv ℂ fun b : Fin 2 => ⨂[ℂ] i, (π i b).KFinite)
    (Semilocal.pairInterchange_tprod _ x)).trans (FiniteTensor.binaryLinearEquiv_tprod _ _ _)

variable {T₀ T₁}

/-- **The joint realization of a pair of cusp forms.** A joint coefficient, regrouped as a pair
of cusp forms `(φ₀, φ₁)` written through the block models, is sent to the function
`m ↦ φ₀(ι_∞(m_{·,0})) φ₁(ι_∞(m_{·,1}))` of the Levi entries at all infinite places, where `ι_∞`
places a family of archimedean components into the adelic group with identity finite
component. -/
def cuspidalJointRealization :
    JointCoefficients (PairFinite T₀ T₁) π →ₗ[ℂ] (JointLevi (placeField (K := F)) (blockShape r t) → ℂ) :=
  LinearMap.pi fun m : JointLevi (placeField (K := F)) (blockShape r t) => (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    ((realizationEval T₀.realization (jointInclusion (r + 1) fun i => m i (0 : Fin 2))).comp
      (blockTensorEquiv T₀ e₀).toLinearMap)
    ((realizationEval T₁.realization (jointInclusion (t + 1) fun i => m i (1 : Fin 2))).comp
      (blockTensorEquiv T₁ e₁).toLinearMap))).comp (pairRegroup T₀ T₁).toLinearMap

theorem cuspidalJointRealization_tmul_tprod
    (a₀ : T₀.finiteInfiniteDecomposition.finite.toSubmodule)
    (a₁ : T₁.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ i (b : Fin 2), (π i b).KFinite)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    cuspidalJointRealization e₀ e₁
        ((a₀ ⊗ₜ a₁) ⊗ₜ PiTensorProduct.tprod ℂ fun i => PiTensorProduct.tprod ℂ (x i)) m =
      realizationEval T₀.realization (jointInclusion (r + 1) fun i => m i (0 : Fin 2))
          (blockTensorEquiv T₀ e₀ (a₀ ⊗ₜ PiTensorProduct.tprod ℂ fun i => x i 0)) *
        realizationEval T₁.realization (jointInclusion (t + 1) fun i => m i (1 : Fin 2))
          (blockTensorEquiv T₁ e₁ (a₁ ⊗ₜ PiTensorProduct.tprod ℂ fun i => x i 1)) := by
  change TensorProduct.lift _ (pairRegroup T₀ T₁ _) = _
  refine (congrArg (TensorProduct.lift _) (pairRegroup_tmul_tprod T₀ T₁ a₀ a₁ x)).trans ?_
  rfl

/-- The two block maps at the place `i` of a pure joint coefficient: the slots at `i` of the two
cusp forms. -/
def pairSlot (i : Index F) (a₀ : T₀.finiteInfiniteDecomposition.finite.toSubmodule)
    (a₁ : T₁.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j (b : Fin 2), (π j b).KFinite)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    ∀ b : Fin (blockShape r t).length, (π i b).KFinite →ₗ[ℂ]
      (Langlands.GeneralLinear ((blockShape r t).size b) (placeField i) → ℂ) :=
  Fin.cons (α := fun b : Fin 2 => (π i b).KFinite →ₗ[ℂ]
      (Langlands.GeneralLinear ((blockShape r t).size b) (placeField i) → ℂ))
    (cuspSlot T₀ e₀ a₀ (fun j => x j 0) i (fun j => m j (0 : Fin 2)))
    (Fin.cons (cuspSlot T₁ e₁ a₁ (fun j => x j 1) i (fun j => m j (1 : Fin 2))) finZeroElim)

/-- On pure coefficients, the slot at `i` of the joint realization is the product of the slots of
the two cusp forms. -/
theorem slotRealization_cuspidalJoint (i : Index F)
    (a₀ : T₀.finiteInfiniteDecomposition.finite.toSubmodule)
    (a₁ : T₁.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j (b : Fin 2), (π j b).KFinite)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    slotRealization (cuspidalJointRealization e₀ e₁) i (a₀ ⊗ₜ a₁)
        (fun j => PiTensorProduct.tprod ℂ (x j)) m =
      productRealization (pairSlot e₀ e₁ i a₀ a₁ x m) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => funext fun a => ?_)
  have hw : Function.update (fun j => PiTensorProduct.tprod ℂ (x j)) i (PiTensorProduct.tprod ℂ u) =
      fun j => PiTensorProduct.tprod ℂ (Function.update x i u j) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  have hx : ∀ b : Fin 2,
      (fun j => Function.update x i u j b) = Function.update (fun j => x j b) i (u b) := by
    intro b
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  have hm : ∀ b : Fin 2,
      (fun j => Function.update m i a j b) = Function.update (fun j => m j b) i (a b) := by
    intro b
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  refine (slotRealization_apply (cuspidalJointRealization e₀ e₁) i (a₀ ⊗ₜ a₁)
    (fun j => PiTensorProduct.tprod ℂ (x j)) m (PiTensorProduct.tprod ℂ u) a).trans ?_
  refine (congrArg (fun w => cuspidalJointRealization e₀ e₁
    ((a₀ ⊗ₜ a₁) ⊗ₜ PiTensorProduct.tprod ℂ w) (Function.update m i a)) hw).trans ?_
  refine (cuspidalJointRealization_tmul_tprod e₀ e₁ a₀ a₁ (Function.update x i u)
    (Function.update m i a)).trans ?_
  refine Eq.symm ((congrFun (productRealization_tprod _ u) a).trans
    ((Fin.prod_univ_two _).trans (congrArg₂ (· * ·) ?_ ?_)))
  · exact congrArg₂ (fun v y => realizationEval T₀.realization (jointInclusion (r + 1) y)
      (blockTensorEquiv T₀ e₀ (a₀ ⊗ₜ PiTensorProduct.tprod ℂ v))) (hx 0).symm (hm 0).symm
  · exact congrArg₂ (fun v y => realizationEval T₁.realization (jointInclusion (t + 1) y)
      (blockTensorEquiv T₁ e₁ (a₁ ⊗ₜ PiTensorProduct.tprod ℂ v))) (hx 1).symm (hm 1).symm

/-- **The pair of cusp forms gives a joint realization.** If the blocks at every infinite place
model the chosen local source subspaces of the two cusp forms, the cusp-form joint realization is a
Levi realization in each infinite place. -/
theorem isJointRealization_cuspidalJoint
    (he₀ : ∀ i, IsBlockModel T₀.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel T₁.placeDensityModels i (π i (1 : Fin 2)) (e₁ i)) :
    IsJointRealization (cuspidalJointRealization e₀ e₁) := by
  refine isJointRealization_of_tprod fun i c x m => ?_
  induction c using TensorProduct.inductionOn with
  | add c c' hc hc' =>
    have h := slotRealization_add (cuspidalJointRealization e₀ e₁) i c c'
      (fun j => PiTensorProduct.tprod ℂ (x j)) m
    rw [h]
    exact hc.add hc'
  | tmul a₀ a₁ =>
    have h := slotRealization_cuspidalJoint e₀ e₁ i a₀ a₁ x m
    rw [h]
    refine isLeviRealization_productRealization _ (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · refine Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0) b
      · exact contMDiff_cuspSlot (ρ := fun j => π j (0 : Fin 2)) _ _ i _
      · exact contMDiff_cuspSlot (ρ := fun j => π j (1 : Fin 2)) _ _ i _
    · refine Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0) b
      · exact cuspSlot_compact (ρ := fun j => π j (0 : Fin 2)) he₀ _ _ i _
      · exact cuspSlot_compact (ρ := fun j => π j (1 : Fin 2)) he₁ _ _ i _
    · refine Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0) b
      · exact cuspSlot_derivative (ρ := fun j => π j (0 : Fin 2)) he₀ _ _ i _
      · exact cuspSlot_derivative (ρ := fun j => π j (1 : Fin 2)) he₁ _ _ i _

end Joint

end Langlands.Global.CuspidalPairEisenstein
