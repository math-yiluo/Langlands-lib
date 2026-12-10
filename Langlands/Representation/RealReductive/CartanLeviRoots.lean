import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanLevi
import Langlands.Representation.RealReductive.CartanRegularFactors

/-! # Roots of the compact Cartan in an attached Levi -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

variable (hLie : ZeroLeviLieAlgebraStatement.{u, v})

/-- Inclusion of the Lie algebra of the reductive realization of `M`. -/
def zeroLeviLieHomInclusion : P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  P.zeroLeviLieAlgebra.incl.comp (P.zeroLeviLieEquiv hLie).symm.toLieHom

@[simp] theorem coe_zeroLeviLieInclusion (X : P.zeroLevi.lieAlgebra) :
    ((P.zeroLeviLieHomInclusion hLie X : R.lieAlgebra) : 𝔸) = (X : 𝔸) := by
  have h := congrArg (fun Y : P.zeroLevi.lieAlgebra => (Y : 𝔸))
    ((P.zeroLeviLieEquiv hLie).apply_symm_apply X)
  change (((P.zeroLeviLieEquiv hLie).symm X : R.lieAlgebra) : 𝔸) = (X : 𝔸)
  simpa only [coe_zeroLeviLieEquiv] using h

theorem zeroLeviLieInclusion_injective : Function.Injective (P.zeroLeviLieHomInclusion hLie) := by
  intro X Y h
  apply Subtype.ext
  simpa only [coe_zeroLeviLieInclusion] using
    congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) h

theorem zeroLeviLieInclusion_mem (X : P.zeroLevi.lieAlgebra) :
    P.zeroLeviLieHomInclusion hLie X ∈ P.zeroLeviLieAlgebra :=
  ((P.zeroLeviLieEquiv hLie).symm X).property

/-- Complexification of the inclusion of the Lie algebra of `M`. -/
def zeroLeviComplexInclusion : P.zeroLevi.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra :=
  LinearMap.baseChange ℂ (P.zeroLeviLieHomInclusion hLie).toLinearMap

@[simp] theorem zeroLeviComplexInclusion_tmul (a : ℂ) (X : P.zeroLevi.lieAlgebra) :
    P.zeroLeviComplexInclusion hLie (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] P.zeroLeviLieHomInclusion hLie X :=
  rfl

theorem zeroLeviComplexInclusion_lie (X Y : P.zeroLevi.complexLieAlgebra) :
    P.zeroLeviComplexInclusion hLie ⁅X, Y⁆ =
      ⁅P.zeroLeviComplexInclusion hLie X, P.zeroLeviComplexInclusion hLie Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | tmul b Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, zeroLeviComplexInclusion_tmul,
        LieHom.map_lie]
    | add Y Z hY hZ => rw [LieRing.lie_add, map_add, hY, hZ, map_add, LieRing.lie_add]
  | add X Z hX hZ => rw [LieRing.add_lie, map_add, hX, hZ, map_add, LieRing.add_lie]

theorem zeroLeviComplexInclusion_injective : Function.Injective (P.zeroLeviComplexInclusion hLie) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (P.zeroLeviLieHomInclusion hLie).toLinearMap (P.zeroLeviLieInclusion_injective hLie)
  rwa [zeroLeviComplexInclusion, LinearMap.baseChange_eq_lTensor]

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include h𝔥 hSplit in
private theorem zeroLeviCartanInclusion_mem (X : P.zeroLeviCartan hLie 𝔥) :
    P.zeroLeviLieHomInclusion hLie (X : P.zeroLevi.lieAlgebra) ∈ 𝔥 ⊓ R.realKAlgebra := by
  obtain ⟨Y, hY, he⟩ := (P.mem_zeroLeviCartan_iff hLie h𝔥 hSplit _).mp X.property
  have hXY : P.zeroLeviLieHomInclusion hLie (X : P.zeroLevi.lieAlgebra) = (Y : R.lieAlgebra) :=
    Subtype.ext ((P.coe_zeroLeviLieInclusion hLie X).trans he)
  rw [hXY]
  exact ⟨Y.property, hY⟩

/-- Inclusion of the compact Levi Cartan into the full Cartan. -/
def zeroLeviCartanInclusion : P.zeroLeviCartan hLie 𝔥 →ₗ[ℝ] 𝔥 :=
  ((P.zeroLeviLieHomInclusion hLie).toLinearMap.comp
    (P.zeroLeviCartan hLie 𝔥).toSubmodule.subtype).codRestrict 𝔥.toSubmodule
      fun X => (P.zeroLeviCartanInclusion_mem hLie h𝔥 hSplit X).1

@[simp] theorem coe_zeroLeviCartanInclusion (X : P.zeroLeviCartan hLie 𝔥) :
    (P.zeroLeviCartanInclusion hLie h𝔥 hSplit X : R.lieAlgebra) =
      P.zeroLeviLieHomInclusion hLie (X : P.zeroLevi.lieAlgebra) :=
  rfl

private theorem zeroLeviCartanInclusion_injective :
    Function.Injective (P.zeroLeviCartanInclusion hLie h𝔥 hSplit) := by
  intro X Y h
  apply Subtype.ext
  exact P.zeroLeviLieInclusion_injective hLie
    (congrArg (fun Z : 𝔥 => (Z : R.lieAlgebra)) h)

private def cartanDagger : 𝔥 →ₗ[ℝ] 𝔥 :=
  (R.daggerLie.comp 𝔥.toSubmodule.subtype).codRestrict 𝔥.toSubmodule
    fun Y => RealReductiveGroup.daggerLie_mem_of_isThetaStableCartan h𝔥 Y Y.property

private def compactProjection : 𝔥 →ₗ[ℝ] 𝔥 :=
  (2 : ℝ)⁻¹ • (LinearMap.id - cartanDagger h𝔥)

private theorem compactProjection_of_add (K A : 𝔥) (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra)
    (hA : (A : R.lieAlgebra) ∈ R.pSpace) :
    compactProjection h𝔥 (K + A) = K := by
  have hKd : cartanDagger h𝔥 K = -K :=
    Subtype.ext (Subtype.ext (R.mem_realKAlgebra.mp hK))
  have hAd : cartanDagger h𝔥 A = A :=
    Subtype.ext (Subtype.ext (R.mem_pSpace.mp hA))
  change (2 : ℝ)⁻¹ • (K + A - cartanDagger h𝔥 (K + A)) = K
  rw [map_add, hKd, hAd, show K + A - (-K + A) = K + K by abel, ← two_smul ℝ K, smul_smul]
  norm_num

private theorem compactProjection_mem (Y : 𝔥) :
    (compactProjection h𝔥 Y : R.lieAlgebra) ∈ R.realKAlgebra := by
  obtain ⟨K, A, hK, hA, rfl⟩ := RealReductiveGroup.exists_cartan_compact_add_split h𝔥 Y
  rwa [compactProjection_of_add h𝔥 K A hK hA]

/-- Every compact vector in the attaching Cartan comes from the compact Levi Cartan. -/
theorem exists_zeroLeviCartanInclusion_eq (K : 𝔥)
    (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra) :
    ∃ X : P.zeroLeviCartan hLie 𝔥, P.zeroLeviCartanInclusion hLie h𝔥 hSplit X = K := by
  let Z : P.zeroLeviLieAlgebra :=
    ⟨K, RealReductiveGroup.mem_zeroLeviLieAlgebra_of_cartan_compact h𝔥 hSplit K hK⟩
  let X : P.zeroLeviCartan hLie 𝔥 := ⟨P.zeroLeviLieEquiv hLie Z, ⟨Z, ⟨K.property, hK⟩, rfl⟩⟩
  exact ⟨X, Subtype.ext (Subtype.ext (by simp [X, Z]))⟩

/-- Projection onto the compact Levi Cartan along the split part of the full Cartan. -/
def zeroLeviCartanProjection : 𝔥 →ₗ[ℝ] P.zeroLeviCartan hLie 𝔥 := by
  let i := P.zeroLeviCartanInclusion hLie h𝔥 hSplit
  have h (Y : 𝔥) : ∃ X, i X = compactProjection h𝔥 Y :=
    P.exists_zeroLeviCartanInclusion_eq hLie h𝔥 hSplit _ (compactProjection_mem h𝔥 Y)
  refine
    { toFun := fun Y => (h Y).choose
      map_add' := fun Y Z => (P.zeroLeviCartanInclusion_injective hLie h𝔥 hSplit) (by
        rw [(h (Y + Z)).choose_spec, map_add, map_add, (h Y).choose_spec, (h Z).choose_spec])
      map_smul' := fun c Y => (P.zeroLeviCartanInclusion_injective hLie h𝔥 hSplit) (by
        rw [(h (c • Y)).choose_spec, map_smul, map_smul, (h Y).choose_spec, RingHom.id_apply]) }

private theorem zeroLeviCartanInclusion_projection (Y : 𝔥) :
    P.zeroLeviCartanInclusion hLie h𝔥 hSplit (P.zeroLeviCartanProjection hLie h𝔥 hSplit Y) =
      compactProjection h𝔥 Y :=
  (P.exists_zeroLeviCartanInclusion_eq hLie h𝔥 hSplit _ (compactProjection_mem h𝔥 Y)).choose_spec

private theorem zeroLeviCartanProjection_of_add (K A : 𝔥)
    (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra) (hA : (A : R.lieAlgebra) ∈ R.pSpace) :
    P.zeroLeviCartanInclusion hLie h𝔥 hSplit (P.zeroLeviCartanProjection hLie h𝔥 hSplit (K + A)) =
      K := by
  rw [zeroLeviCartanInclusion_projection, compactProjection_of_add h𝔥 K A hK hA]

@[simp] theorem zeroLeviCartanProjection_inclusion (X : P.zeroLeviCartan hLie 𝔥) :
    P.zeroLeviCartanProjection hLie h𝔥 hSplit (P.zeroLeviCartanInclusion hLie h𝔥 hSplit X) = X := by
  apply P.zeroLeviCartanInclusion_injective hLie h𝔥 hSplit
  let K := P.zeroLeviCartanInclusion hLie h𝔥 hSplit X
  change P.zeroLeviCartanInclusion hLie h𝔥 hSplit (P.zeroLeviCartanProjection hLie h𝔥 hSplit K) = K
  simpa only [add_zero] using P.zeroLeviCartanProjection_of_add hLie h𝔥 hSplit K 0
    (P.zeroLeviCartanInclusion_mem hLie h𝔥 hSplit X).2 R.pSpace.zero_mem

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "ι" => P.zeroLeviCartanInclusion hLie h𝔥 hSplit
local notation "q" => P.zeroLeviCartanProjection hLie h𝔥 hSplit
local notation "J" => P.zeroLeviComplexInclusion hLie

include h𝔥 in
private theorem imaginaryRoot_eq_zero_of_mem_pSpace {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (A : 𝔥) (hA : (A : R.lieAlgebra) ∈ R.pSpace) :
    α A = 0 :=
  Complex.ext (hα.2 A) (RealReductiveGroup.cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hα.1 A hA)

include hSplit in
private theorem lie_tmul_split_zero (A : 𝔥) (hA : (A : R.lieAlgebra) ∈ R.pSpace)
    (W : P.zeroLevi.complexLieAlgebra) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (A : R.lieAlgebra), J W⁆ = 0 := by
  have hA' : (((A : 𝔥) : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
    rw [hSplit]
    exact Submodule.mem_map_of_mem ⟨A.property, hA⟩
  induction W using TensorProduct.inductionOn with
  | tmul z W =>
    have hc := (P.mem_zeroLeviLieAlgebra _).mp (P.zeroLeviLieInclusion_mem hLie W) _ hA'
    have hb : ⁅(A : R.lieAlgebra), P.zeroLeviLieHomInclusion hLie W⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr hc.1.symm)
    rw [zeroLeviComplexInclusion_tmul, LieAlgebra.ExtendScalars.bracket_tmul, hb,
      TensorProduct.tmul_zero]
  | add W Z hW hZ => rw [map_add, LieRing.lie_add, hW, hZ, add_zero]

include h𝔥 hSplit in
/-- The imaginary root spaces of the full Cartan lie in the complexified zero Levi. -/
theorem exists_zeroLeviComplexInclusion_eq {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) {V : R.complexLieAlgebra} (hV : V ∈ R.cartanRootSpace 𝔥 α) :
    ∃ W, J W = V := by
  obtain ⟨X, Y, hXY⟩ := R.exists_eq_one_tmul_add_I_tmul V
  have hparts (H : R.lieAlgebra) (hH : H ∈ 𝔥) (hHp : H ∈ R.pSpace) :
      ((X : 𝔸) * H = H * X ∧ traceForm (X : 𝔸) (H : 𝔸) = 0) ∧
      ((Y : 𝔸) * H = H * Y ∧ traceForm (Y : 𝔸) (H : 𝔸) = 0) := by
    let A : 𝔥 := ⟨H, hH⟩
    have hb := (R.mem_cartanRootSpace 𝔥).mp hV A
    rw [imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 hα A hHp, zero_smul, hXY, LieRing.lie_add,
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul] at hb
    have hXb : ⁅H, X⁆ = 0 := by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hb
    have hYb : ⁅H, Y⁆ = 0 := by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hb
    have hH0 : (1 : ℂ) ⊗ₜ[ℝ] H ∈ R.cartanRootSpace 𝔥 0 := by
      rw [RealReductiveGroup.mem_cartanRootSpace]
      intro B
      have hB : ⁅(B : R.lieAlgebra), H⁆ = 0 :=
        Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan h𝔥.1 B.property hH).eq)
      simp [LieAlgebra.ExtendScalars.bracket_tmul, hB]
    have ht : R.complexTraceForm V ((1 : ℂ) ⊗ₜ[ℝ] H) = 0 := by
      by_contra ht
      exact hα.1.1 (by simpa using RealReductiveGroup.add_eq_zero_of_complexTraceForm_ne_zero hV hH0 ht)
    rw [hXY, map_add, LinearMap.add_apply, R.complexTraceForm_tmul, R.complexTraceForm_tmul,
      mul_one, mul_one] at ht
    refine ⟨⟨(sub_eq_zero.mp (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hXb)).symm, ?_⟩,
      ⟨(sub_eq_zero.mp (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hYb)).symm, ?_⟩⟩
    · change regularTrace 𝔸 ((X : 𝔸) * (H : 𝔸)) = 0
      simpa [Complex.real_smul, RealReductiveGroup.lieAlgebraTraceForm_apply] using
        congrArg Complex.re ht
    · change regularTrace 𝔸 ((Y : 𝔸) * (H : 𝔸)) = 0
      simpa [Complex.real_smul, RealReductiveGroup.lieAlgebraTraceForm_apply] using
        congrArg Complex.im ht
  have hx : X ∈ P.zeroLeviLieAlgebra := (P.mem_zeroLeviLieAlgebra X).mpr fun H hH => by
    rw [hSplit] at hH
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.mp hH
    exact (hparts A hA.1 hA.2).1
  have hy : Y ∈ P.zeroLeviLieAlgebra := (P.mem_zeroLeviLieAlgebra Y).mpr fun H hH => by
    rw [hSplit] at hH
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.mp hH
    exact (hparts A hA.1 hA.2).2
  let X' := P.zeroLeviLieEquiv hLie ⟨X, hx⟩
  let Y' := P.zeroLeviLieEquiv hLie ⟨Y, hy⟩
  have hx' : P.zeroLeviLieHomInclusion hLie X' = X := Subtype.ext (by simp [X'])
  have hy' : P.zeroLeviLieHomInclusion hLie Y' = Y := Subtype.ext (by simp [Y'])
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] X' + Complex.I ⊗ₜ[ℝ] Y', ?_⟩
  rw [map_add, zeroLeviComplexInclusion_tmul, zeroLeviComplexInclusion_tmul, hx', hy', ← hXY]

/-- Eigenspaces in the compact Levi Cartan map to eigenspaces of the extended weights. -/
theorem zeroLeviComplexInclusion_mem_cartanRootSpace_iff {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : ∀ A : 𝔥, (A : R.lieAlgebra) ∈ R.pSpace → α A = 0)
    (W : P.zeroLevi.complexLieAlgebra) :
    J W ∈ R.cartanRootSpace 𝔥 α ↔ W ∈ P.zeroLevi.cartanRootSpace 𝔟 (α.comp ι) := by
  rw [RealReductiveGroup.mem_cartanRootSpace, RealReductiveGroup.mem_cartanRootSpace]
  constructor
  · intro hW B
    apply P.zeroLeviComplexInclusion_injective hLie
    rw [P.zeroLeviComplexInclusion_lie, P.zeroLeviComplexInclusion_tmul, map_smul]
    exact hW (ι B)
  · intro hW Y
    obtain ⟨K, A, hK, hA, rfl⟩ := RealReductiveGroup.exists_cartan_compact_add_split h𝔥 Y
    have hι := P.zeroLeviCartanProjection_of_add hLie h𝔥 hSplit K A hK hA
    have h := congrArg J (hW (q (K + A)))
    rw [P.zeroLeviComplexInclusion_lie, P.zeroLeviComplexInclusion_tmul, map_smul] at h
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (ι (q (K + A)) : R.lieAlgebra), J W⁆ =
      α (ι (q (K + A))) • J W at h
    rw [hι] at h
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] ((K : R.lieAlgebra) + (A : R.lieAlgebra)), J W⁆ =
      α (K + A) • J W
    rwa [TensorProduct.tmul_add, LieRing.add_lie, P.lie_tmul_split_zero hLie hSplit A hA,
      add_zero, map_add α, hα A hA, add_zero]

private theorem restriction_extension (β : 𝔟 →ₗ[ℝ] ℂ) : (β.comp q).comp ι = β := by
  ext B
  simp

private theorem extension_restriction {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α) :
    (α.comp ι).comp q = α := by
  ext Y
  obtain ⟨K, A, hK, hA, rfl⟩ := RealReductiveGroup.exists_cartan_compact_add_split h𝔥 Y
  simp only [LinearMap.comp_apply, P.zeroLeviCartanProjection_of_add hLie h𝔥 hSplit K A hK hA,
    map_add α, imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 hα A hA, add_zero]

/-- An imaginary Cartan root restricts to a root of the Levi's compact Cartan. -/
theorem isCartanRoot_restriction {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α) :
    P.zeroLevi.IsCartanRoot 𝔟 (α.comp ι) := by
  refine ⟨?_, ?_⟩
  · intro h
    apply hα.1.1
    rw [← P.extension_restriction hLie h𝔥 hSplit hα, h, LinearMap.zero_comp]
  · obtain ⟨V, hV, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
    obtain ⟨W, rfl⟩ := P.exists_zeroLeviComplexInclusion_eq hLie h𝔥 hSplit hα hV
    rw [Submodule.ne_bot_iff]
    exact ⟨W,
      (P.zeroLeviComplexInclusion_mem_cartanRootSpace_iff hLie h𝔥 hSplit
        (imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 hα) W).mp hV,
      fun h => hV0 (by rw [h, map_zero])⟩

/-- Every compact Levi Cartan root extends by zero to an imaginary Cartan root. -/
theorem isImaginaryCartanRoot_extension {β : 𝔟 →ₗ[ℝ] ℂ} (hβ : P.zeroLevi.IsCartanRoot 𝔟 β) :
    R.IsImaginaryCartanRoot 𝔥 (β.comp q) := by
  have h𝔟 := P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit
  refine ⟨⟨?_, ?_⟩, fun Y => RealReductiveGroup.cartanRoot_re_eq_zero_of_mem_realKAlgebra
    h𝔟.isThetaStableCartan hβ (q Y) (h𝔟.2 (q Y).property)⟩
  · intro h
    apply hβ.1
    rw [← P.restriction_extension hLie h𝔥 hSplit β, h, LinearMap.zero_comp]
  · have hs (A : 𝔥) (hA : (A : R.lieAlgebra) ∈ R.pSpace) : (β.comp q) A = 0 := by
      have he := P.zeroLeviCartanProjection_of_add hLie h𝔥 hSplit 0 A R.realKAlgebra.zero_mem hA
      rw [zero_add, ← (ι).map_zero] at he
      have hq := (P.zeroLeviCartanInclusion_injective hLie h𝔥 hSplit) he
      simp [hq]
    obtain ⟨W, hW, hW0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
    rw [Submodule.ne_bot_iff]
    refine ⟨J W,
      (P.zeroLeviComplexInclusion_mem_cartanRootSpace_iff hLie h𝔥 hSplit hs W).mpr ?_, ?_⟩
    · rwa [P.restriction_extension hLie h𝔥 hSplit β]
    · intro h
      apply hW0
      apply P.zeroLeviComplexInclusion_injective hLie
      rwa [map_zero]

open Classical

/-- The Levi positive system obtained by restricting the positive imaginary roots. -/
def zeroLeviPositiveSystem (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) : Finset (𝔟 →ₗ[ℝ] ℂ) :=
  (Φ.filter (R.IsImaginaryCartanRoot 𝔥)).image (fun α => α.comp ι)

theorem mem_zeroLeviPositiveSystem_iff (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (β : 𝔟 →ₗ[ℝ] ℂ) :
    β ∈ P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ ↔
      β.comp q ∈ Φ ∧ R.IsImaginaryCartanRoot 𝔥 (β.comp q) := by
  rw [zeroLeviPositiveSystem, Finset.mem_image, ← Finset.mem_filter]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rwa [P.extension_restriction hLie h𝔥 hSplit (Finset.mem_filter.mp hα).2]
  · intro hβ
    exact ⟨β.comp q, hβ, P.restriction_extension hLie h𝔥 hSplit β⟩

theorem mem_zeroLeviPositiveSystem_iff_restrict (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (β : 𝔟 →ₗ[ℝ] ℂ) :
    β ∈ P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ ↔
      ∃ α ∈ Φ.filter (R.IsImaginaryCartanRoot 𝔥), ∀ (X : 𝔟) (Y : 𝔥),
        ((X : P.zeroLevi.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → β X = α Y := by
  rw [zeroLeviPositiveSystem, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α, hα, fun X Y hXY => ?_⟩
    have h : ι X = Y := Subtype.ext (Subtype.ext (by simpa using hXY))
    exact congrArg α h
  · rintro ⟨α, hα, he⟩
    exact ⟨α, hα, LinearMap.ext fun X => (he X (ι X) (by simp)).symm⟩

theorem zeroLeviPositiveSystem_isCartanPositiveSystem {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) :
    P.zeroLevi.IsCartanPositiveSystem 𝔟 (P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ) := by
  have hmem := P.mem_zeroLeviPositiveSystem_iff hLie h𝔥 hSplit Φ
  have hneg (β : 𝔟 →ₗ[ℝ] ℂ) : (-β).comp q = -(β.comp q) := rfl
  have hroot (β : 𝔟 →ₗ[ℝ] ℂ) (hβ : R.IsImaginaryCartanRoot 𝔥 (β.comp q)) :
      P.zeroLevi.IsCartanRoot 𝔟 β := by
    simpa only [P.restriction_extension hLie h𝔥 hSplit β] using
      P.isCartanRoot_restriction hLie h𝔥 hSplit hβ
  refine ⟨fun β => ?_, fun β hβ hn => ?_, fun β hβ γ hγ hsum => ?_⟩
  · constructor
    · intro hβ
      have h := P.isImaginaryCartanRoot_extension hLie h𝔥 hSplit hβ
      rcases (hΦ.1 (β.comp q)).mp h.1 with hp | hn
      · exact Or.inl ((hmem β).mpr ⟨hp, h⟩)
      · have hi := (hΦ.isImaginaryCartanRoot_neg_iff hn).mp (by simpa only [neg_neg] using h)
        exact Or.inr ((hmem (-β)).mpr (by rw [hneg]; exact ⟨hn, hi⟩))
    · rintro (hβ | hn)
      · exact hroot β ((hmem β).mp hβ).2
      · obtain ⟨hp, hi⟩ := (hmem (-β)).mp hn
        rw [hneg] at hp hi
        exact hroot β (by simpa only [neg_neg] using (hΦ.isImaginaryCartanRoot_neg_iff hp).mpr hi)
  · exact hΦ.2.1 _ ((hmem β).mp hβ).1 (by simpa only [hneg] using ((hmem (-β)).mp hn).1)
  · have him := P.isImaginaryCartanRoot_extension hLie h𝔥 hSplit hsum
    refine (hmem (β + γ)).mpr ⟨?_, him⟩
    exact hΦ.2.2 _ ((hmem β).mp hβ).1 _ ((hmem γ).mp hγ).1 him.1

private theorem zeroLeviComplexInclusion_adjoint (g : P.zeroLeviSubgroup)
    (W : P.zeroLevi.complexLieAlgebra) :
    J (P.zeroLevi.complexAdjoint g W) = R.complexAdjoint (g : G) (J W) := by
  induction W using TensorProduct.inductionOn with
  | tmul a X =>
    simp only [RealReductiveGroup.complexAdjoint_tmul, zeroLeviComplexInclusion_tmul]
    congr 1
    apply Subtype.ext
    simp only [coe_zeroLeviLieInclusion, RealReductiveGroup.coe_adjoint_apply,
      P.zeroLevi_toUnits_apply]
  | add W Z hW hZ => simp only [map_add, hW, hZ]

/-- The root character of a compact Levi Cartan root is the original imaginary
root character evaluated at the same group element. -/
theorem zeroLeviCartanRootCharacter_eq {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (b : P.zeroLevi.cartanSubgroup 𝔟) (a : R.cartanSubgroup 𝔥)
    (hab : (((b : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((a : R.zeroGroup) : G)) :
    P.zeroLevi.cartanRootCharacter 𝔟 (α.comp ι) b = R.cartanRootCharacter 𝔥 α a := by
  obtain ⟨V, hV, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  obtain ⟨W, rfl⟩ := P.exists_zeroLeviComplexInclusion_eq hLie h𝔥 hSplit hα hV
  have hW := (P.zeroLeviComplexInclusion_mem_cartanRootSpace_iff hLie h𝔥 hSplit
    (imaginaryRoot_eq_zero_of_mem_pSpace h𝔥 hα) W).mp hV
  have h𝔟 := P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit
  have hb := RealReductiveGroup.complexAdjoint_eq_rootCharacter_smul h𝔟.isThetaStableCartan
    (P.isCartanRoot_restriction hLie h𝔥 hSplit hα) b hW
  have ha := RealReductiveGroup.complexAdjoint_eq_rootCharacter_smul h𝔥 hα.1 a hV
  have he := congrArg J hb
  rw [P.zeroLeviComplexInclusion_adjoint, hab, ha, map_smul] at he
  exact Units.ext (smul_left_injective ℂ hV0 he.symm)

/-- An imaginary root is determined by its restriction to the compact Cartan. -/
theorem restrictImaginaryRoots_injOn :
    Set.InjOn (fun (α : 𝔥 →ₗ[ℝ] ℂ) => α.comp ι)
      {α | R.IsImaginaryCartanRoot 𝔥 α} := by
  intro α hα β hβ he
  change α.comp ι = β.comp ι at he
  have ha := P.extension_restriction hLie h𝔥 hSplit hα
  have hb := P.extension_restriction hLie h𝔥 hSplit hβ
  rw [← ha, ← hb, he]

/-- Products of factors of the root characters agree on the compact Cartan
under restriction of the imaginary system. -/
theorem zeroLeviCartanRootCharacter_prod_eq {U : Type*} [CommMonoid U] (f : ℂˣ → U)
    (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (b : P.zeroLevi.cartanSubgroup 𝔟) (a : R.cartanSubgroup 𝔥)
    (hab : (((b : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((a : R.zeroGroup) : G)) :
    (∏ β ∈ P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ, f (P.zeroLevi.cartanRootCharacter 𝔟 β b)) =
      ∏ α ∈ Φ.filter (R.IsImaginaryCartanRoot 𝔥), f (R.cartanRootCharacter 𝔥 α a) := by
  have hInjective : Set.InjOn (fun (α : 𝔥 →ₗ[ℝ] ℂ) => α.comp ι)
      (↑(Φ.filter (R.IsImaginaryCartanRoot 𝔥)) : Set (𝔥 →ₗ[ℝ] ℂ)) :=
    fun _ hα _ hβ e => P.restrictImaginaryRoots_injOn hLie h𝔥 hSplit
      (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2 e
  rw [zeroLeviPositiveSystem, Finset.prod_image hInjective]
  exact Finset.prod_congr rfl fun α hα =>
    congrArg f (P.zeroLeviCartanRootCharacter_eq hLie h𝔥 hSplit (Finset.mem_filter.mp hα).2 b a hab)

/-- The products of the root characters agree on the compact Cartan. -/
theorem zeroLeviRhoSquareCharacter_eq (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (b : P.zeroLevi.cartanSubgroup 𝔟) (a : R.cartanSubgroup 𝔥)
    (hab : (((b : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((a : R.zeroGroup) : G)) :
    P.zeroLevi.rhoSquareCharacter 𝔟 (P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ) b =
      R.rhoSquareCharacter 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) a := by
  simp only [RealReductiveGroup.rhoSquareCharacter, MonoidHom.finsetProd_apply]
  exact P.zeroLeviCartanRootCharacter_prod_eq hLie h𝔥 hSplit id Φ b a hab

end Langlands.RealReductive.ParabolicPair
