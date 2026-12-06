import Langlands.Shimura.PEL.HarrisKottwitzMatrixCompactProduct
import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementInfinitesimal
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.Category.FiniteIndexRestriction

/-! # Lie and group comparisons on finite-dimensional compact-complement subspaces -/

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => harrisMatrixCompactComplement n d
local notation "I₀" => {i : I // i ≠ d}
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "L₀" => (I₀ → Mat)
local notation "revM" => Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))

/-- Inclusion of the compact-complement Lie algebra in reversed matrix coordinates. -/
def harrisMatrixComplementLieInclusion : L₀ →ₗ⁅ℂ⁆ L where
  toFun Z := HarrisUnitaryLieAlgebra.mk fun i => if h : i = d then 0 else revM (Z ⟨i, h⟩)
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases h : i = d
    · simp [h]
    · simp [h]
      rfl
  map_smul' z X := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases h : i = d <;> simp [h]
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    change (if h : i = d then 0 else revM (⁅X ⟨i, h⟩, Y ⟨i, h⟩⁆)) = _
    change _ = ⁅(if h : i = d then 0 else revM (X ⟨i, h⟩)),
      (if h : i = d then 0 else revM (Y ⟨i, h⟩))⁆
    by_cases h : i = d
    · simp [h]
    · simp only [dite_eq_right h]
      exact (revM).toLieEquiv.map_lie _ _

local notation "incL" => harrisMatrixComplementLieInclusion n d

private theorem complementLieInclusion_single (i : I₀) (Z : Mat) :
    incL (Pi.single i Z) = harrisMatrixPlaceLie n I i.val Z := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  change (if h : j = d then 0 else revM ((Pi.single i Z : L₀) ⟨j, h⟩)) =
    (Pi.single i.val (revM Z) : I → Mat) j
  by_cases hj : j = d
  · subst j
    rw [dite_eq_left rfl, Pi.single_eq_of_ne i.property.symm]
  · rw [dite_eq_right hj]
    by_cases hi : j = i.val
    · subst j
      rw [show (⟨i.val, hj⟩ : I₀) = i from Subtype.ext rfl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (show (⟨j, hj⟩ : I₀) ≠ i from fun h => hi (congrArg Subtype.val h)),
        Pi.single_eq_of_ne hi, map_zero]

private theorem complementLieInclusion_eq_sum [Fintype I₀] (Z : L₀) :
    incL Z = ∑ i : I₀, harrisMatrixPlaceLie n I i.val (Z i) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  change (if h : j = d then 0 else revM (Z ⟨j, h⟩)) =
    (∑ i : I₀, (Pi.single i.val (revM (Z i)) : I → Mat)) j
  rw [Finset.sum_apply]
  by_cases hj : j = d
  · subst j
    rw [dite_eq_left rfl]
    exact (Finset.sum_eq_zero fun i _ => by rw [Pi.single_eq_of_ne i.property.symm]).symm
  · rw [dite_eq_right hj, Finset.sum_eq_single ⟨j, hj⟩]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne (show j ≠ i.val from fun he => hi (Subtype.ext he.symm))]
    · exact fun h => (h (Finset.mem_univ _)).elim

private theorem complement_exp_mem {Y : L} (hY : Y ∈ harrisUnitaryRealForm n I d)
    (hd : Y.matrices d = 0) (t : ℝ) : harrisUnitaryExpCurve Y hY t ∈ J := by
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Units.ext
  funext u
  change NormedSpace.exp (t • Y.matrices d) = 1
  rw [hd, smul_zero, NormedSpace.exp_zero]

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R.action))
  [FiniteDimensional ℂ X.toSubmodule]
  (hX : X.toSubmodule ≤ (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule)

local notation "F" => X.toSubmodule
local notation "Vfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule
local notation "jF" => (Submodule.inclusion hX : F →ₗ[ℂ] Vfin)
local notation "ρF" => X.toRepresentation
local notation "ξR" => R.lie.comp incL

private theorem complementLie_mem [Finite I] (Z : L₀) (v : F) :
    (ξR Z (jF v) : R.Space) ∈ F := by
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  change (R.lie (incL Z) (jF v) : R.Space) ∈ F
  rw [complementLieInclusion_eq_sum, map_sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact (harrisMatrixCompactPlaceLieAction n d R F
    (fun c _ hv => X.apply_mem_toSubmodule c hv) hX i.val i.property (Z i) v).property

/-- The compact-complement Lie action on a finite-dimensional subrepresentation
of the full compact-finite space. -/
def harrisMatrixComplementLieAction [Finite I] : L₀ →ₗ⁅ℂ⁆ Module.End ℂ F where
  toFun Z :=
    { toFun := fun v => ⟨ξR Z (jF v), complementLie_mem n d R X hX Z v⟩
      map_add' := fun x y => Subtype.ext
        (congrArg (fun w : Vfin => (w : R.Space)) (map_add ((ξR) Z) (jF x) (jF y)))
      map_smul' := fun c x => Subtype.ext
        (congrArg (fun w : Vfin => (w : R.Space)) (map_smul ((ξR) Z) c (jF x))) }
  map_add' Z W := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun (map_add (ξR) Z W) (jF v)))
  map_smul' c Z := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun (map_smul (ξR) c Z) (jF v)))
  map_lie' {Z W} := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun ((ξR).map_lie Z W) (jF v)))

local notation "ξF" => harrisMatrixComplementLieAction n d R X hX

theorem harrisMatrixComplementLieAction_single [Finite I] (i : I₀) (Z : Mat) :
    ξF (Pi.single i Z) = harrisMatrixCompactPlaceLieAction n d R F
      (fun c _ hv => X.apply_mem_toSubmodule c hv) hX i.val i.property Z :=
  LinearMap.ext fun v => Subtype.ext <| congrArg
    (fun Y : L => (R.lie Y (jF v) : R.Space)) (complementLieInclusion_single n d i Z)

private def complementCurve (Z : L₀) (hZ : incL Z ∈ harrisUnitaryRealForm n I d) (t : ℝ) : J :=
  ⟨harrisUnitaryExpCurve (incL Z) hZ t, complement_exp_mem n d hZ (by
    change (if h : d = d then 0 else revM (Z ⟨d, h⟩)) = 0
    rw [dite_eq_left rfl]) t⟩

private theorem exists_complementCurve (c : J) :
    ∃ (Z : L₀) (hZ : incL Z ∈ harrisUnitaryRealForm n I d), complementCurve n d Z hZ 1 = c := by
  obtain ⟨Y, hY, hd, he⟩ := harrisMatrixCompactExponential_statement n d c
  let Z : L₀ := fun i => (revM).symm (Y.matrices i.val)
  have h : incL Z = Y := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    change (if h : i = d then 0 else revM ((revM).symm (Y.matrices i))) = Y.matrices i
    by_cases hi : i = d
    · subst i
      rw [dite_eq_left rfl, hd]
    · rw [dite_eq_right hi, AlgEquiv.apply_symm_apply]
  have hZ : incL Z ∈ harrisUnitaryRealForm n I d := h.symm ▸ hY
  refine ⟨Z, hZ, Subtype.ext ?_⟩
  apply Subtype.ext
  apply Units.ext
  funext i
  change NormedSpace.exp ((1 : ℝ) • (incL Z).matrices i) = c.val.val.val i
  rw [h]
  exact congrArg (fun g : HarrisUnitaryGroup n I d => g.val.val i) he

private theorem complementOrbit_hasDerivAt [Finite I] (Z : L₀)
    (hZ : incL Z ∈ harrisUnitaryRealForm n I d) (v : F) (ℓ : F →ₗ[ℂ] ℂ) (s : ℝ) :
    HasDerivAt (fun t => ℓ (ρF (complementCurve n d Z hZ t) v))
      (ℓ (ρF (complementCurve n d Z hZ s) (ξF Z v))) s := by
  let γ := complementCurve n d Z hZ
  have hadd (a b : ℝ) : γ (a + b) = γ a * γ b :=
    Subtype.ext (harrisUnitaryExpCurve_add (incL Z) hZ a b)
  have hzero : HasDerivAt (fun t => ρF (γ t) v) (ξF Z v) 0 := by
    have h := R.differentiates (incL Z) hZ (jF v)
    refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_subtype_rng.mpr ?_)
    exact (hasDerivAt_iff_tendsto_slope.mp h).congr fun t => rfl
  let ℓₛ := LinearMap.toContinuousLinearMap (ℓ.comp (ρF (γ s)))
  have h := (ℓₛ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hzero
  rw [← sub_self s] at h
  refine (h.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (ρF (γ t) v) = ℓ (ρF (γ s) (ρF (γ (t - s)) v))
  rw [← Module.End.mul_apply, ← map_mul, ← hadd, add_sub_cancel]

private theorem zero_of_linear_ode {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (D : Module.End ℂ V) (f : ℝ → V →ₗ[ℂ] ℂ)
    (hf : ∀ t v, HasDerivAt (fun s => f s v) (f t (D v)) t) (hzero : f 0 = 0)
    (t : ℝ) (v : V) : f t v = 0 := by
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun i j => b.repr (D (b j)) i
  have hsum (s : ℝ) (j : Fin (Module.finrank ℂ V)) :
      f s (D (b j)) = ∑ i, f s (b i) * M i j := by
    conv_lhs => rw [← b.sum_repr (D (b j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hz := ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul (A := M)
    (r := fun s j => f s (b j))
    (fun s => hasDerivAt_pi.mpr fun j => by
      have h := hf s (b j)
      rw [hsum] at h
      exact h)
    (funext fun j => by simp only [hzero, LinearMap.zero_apply, Pi.zero_apply])
  have ht : f t = 0 := b.ext fun j => congrFun (congrFun hz t) j
  rw [ht, LinearMap.zero_apply]

theorem harrisMatrixComplement_group_stable [Finite I] (S : Submodule ℂ F)
    (hS : ∀ Z v, v ∈ S → ξF Z v ∈ S) : ∀ c v, v ∈ S → ρF c v ∈ S := by
  intro c v hv
  obtain ⟨Z, hZ, rfl⟩ := exists_complementCurve n d c
  let γ := complementCurve n d Z hZ
  have hγ : γ 0 = 1 := Subtype.ext (isHarrisUnitaryTangent_expCurve (incL Z) hZ).1
  let D := (ξF Z).restrict (hS Z)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ hℓ
  let f (t : ℝ) : S →ₗ[ℂ] ℂ := ℓ.comp ((ρF (γ t)).comp S.subtype)
  refine zero_of_linear_ode D f (fun t u => ?_) ?_ 1 ⟨v, hv⟩
  · exact complementOrbit_hasDerivAt n d R X hX Z hZ u.val ℓ t
  · ext u
    change ℓ (ρF (γ 0) u.val) = 0
    rw [hγ, map_one, Module.End.one_apply]
    exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ u.property

theorem isIrreducibleLie_harrisMatrixComplement [Finite I] (hA : IsAtom X) :
    IsIrreducibleLieRepresentation ξF := by
  have hρ := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom X hA
  have hnonzero : X.toSubmodule ≠ ⊥ := fun h =>
    hA.ne_bot (Subrepresentation.toSubmodule_injective h)
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hnonzero, fun S hS => ?_⟩
  let T : Subrepresentation ρF :=
    ⟨S, fun c _ hv => harrisMatrixComplement_group_stable n d R X hX S hS c _ hv⟩
  rcases hρ.eq_bot_or_eq_top T with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

variable (R' : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X' : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R'.action))
  [FiniteDimensional ℂ X'.toSubmodule]
  (hX' : X'.toSubmodule ≤
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R'.action)).toSubmodule)

local notation "F'" => X'.toSubmodule
local notation "ρF'" => X'.toRepresentation
local notation "ξF'" => harrisMatrixComplementLieAction n d R' X' hX'

/-- An intertwiner of the compact-complement Lie actions on finite-dimensional
subrepresentations of the compact-finite spaces also intertwines their group actions. -/
def HarrisMatrixComplementGroupIntertwiningStatement [Finite I] : Prop :=
  ∀ (T : F →ₗ[ℂ] F'), (∀ Z v, T (ξF Z v) = ξF' Z (T v)) →
    ∀ c v, T (ρF c v) = ρF' c (T v)

theorem harrisMatrixComplementGroupIntertwining_statement [Finite I] :
    HarrisMatrixComplementGroupIntertwiningStatement n d R X hX R' X' hX' := by
  intro T hT c v
  obtain ⟨Z, hZ, rfl⟩ := exists_complementCurve n d c
  let γ := complementCurve n d Z hZ
  have hγ : γ 0 = 1 := Subtype.ext (isHarrisUnitaryTangent_expCurve (incL Z) hZ).1
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let f (t : ℝ) : F →ₗ[ℂ] ℂ :=
    (ℓ.comp T).comp (ρF (γ t)) - ℓ.comp ((ρF' (γ t)).comp T)
  rw [map_sub]
  refine zero_of_linear_ode (ξF Z) f (fun t w => ?_) ?_ 1 v
  · have h₁ := complementOrbit_hasDerivAt n d R X hX Z hZ w (ℓ.comp T) t
    have h₂ := complementOrbit_hasDerivAt n d R' X' hX' Z hZ (T w) ℓ t
    rw [← hT Z w] at h₂
    exact h₁.sub h₂
  · ext w
    change ℓ (T (ρF (γ 0) w)) - ℓ (ρF' (γ 0) (T w)) = 0
    rw [hγ, map_one, map_one, Module.End.one_apply, Module.End.one_apply, sub_self]

end Langlands.Shimura.KottwitzReal
