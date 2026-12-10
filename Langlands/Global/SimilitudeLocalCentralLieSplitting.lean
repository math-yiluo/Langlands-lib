import Langlands.Global.SimilitudeLieBaseChange
import Langlands.Global.SimilitudeRealSplitTraceForm

/-! # The central and special unitary directions of the similitude Lie algebra -/

noncomputable section

open Function Langlands.Algebra Module Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "C" => Subalgebra.toSubmodule (Subalgebra.center ℚ B)

/-- The central subspace of the rational similitude Lie algebra. -/
def rationalCentralSimilitudeLie : Submodule ℚ B := C ⊓ σ.lieAlgebra

local notation "Z" => σ.rationalCentralSimilitudeLie
local notation "S" => σ.rationalSpecialUnitaryLie

/-- The central similitude Lie subspace is preserved by a hermitian twist. -/
theorem rationalCentralSimilitudeLie_hermitianTwist (a : Bˣ) (ha : σ (a : B) = a) :
    (σ.hermitianTwist a ha).rationalCentralSimilitudeLie = Z :=
  σ.rationalCenter_inf_lieAlgebra_hermitianTwist a ha

private def sumEquiv {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {P Q L : Submodule F A} (h : Disjoint P Q) (hspan : P ⊔ Q = L) :
    (P × Q) ≃ₗ[F] L := by
  let f := P.subtype.coprod Q.subtype
  have hr : LinearMap.range f = L := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    exact hspan
  have hi : Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    rwa [Submodule.range_subtype, Submodule.range_subtype]
  exact (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ hr)

variable [FiniteDimensional ℚ B] [IsSimpleRing B]

/-- Addition identifies the two rational summands with the full similitude Lie algebra. -/
def rationalSimilitudeLieSumEquiv : (Z × S) ≃ₗ[ℚ] σ.lieAlgebra :=
  sumEquiv (σ.disjoint_rationalCenter_specialUnitaryLie.mono_left inf_le_left)
    σ.rationalCenter_sup_specialUnitaryLie_eq_lieAlgebra

@[simp]
theorem coe_rationalSimilitudeLieSumEquiv (x : Z × S) :
    (σ.rationalSimilitudeLieSumEquiv x : B) = (x.1 : B) + (x.2 : B) := rfl

/-- The regular trace pairing on the central similitude Lie subspace. -/
def rationalCentralSimilitudeTraceForm : LinearMap.BilinForm ℚ Z :=
  (regularTraceForm ℚ B).restrict Z

/-- A basis adapted to the two summands has block diagonal Gram matrix. -/
theorem det_lieAlgebraTraceForm_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (bZ : Module.Basis ι ℚ Z) (bS : Module.Basis κ ℚ S) :
    (σ.lieAlgebraTraceForm.toMatrix ((bZ.prod bS).map σ.rationalSimilitudeLieSumEquiv)).det =
      (σ.rationalCentralSimilitudeTraceForm.toMatrix bZ).det *
        (σ.rationalSpecialUnitaryLieTraceForm.toMatrix bS).det := by
  let b := (bZ.prod bS).map σ.rationalSimilitudeLieSumEquiv
  have hz (i : ι) : (b (Sum.inl i) : B) = (bZ i : B) := by
    simp [b]
  have hs (i : κ) : (b (Sum.inr i) : B) = (bS i : B) := by
    simp [b]
  have he : σ.lieAlgebraTraceForm.toMatrix b =
      Matrix.fromBlocks (σ.rationalCentralSimilitudeTraceForm.toMatrix bZ) 0 0
        (σ.rationalSpecialUnitaryLieTraceForm.toMatrix bS) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.BilinForm.toMatrix_apply]
      change regularTraceForm ℚ B (b (.inl i) : B) (b (.inl j) : B) =
        regularTraceForm ℚ B (bZ i) (bZ j)
      rw [hz, hz]
    · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.BilinForm.toMatrix_apply, Matrix.zero_apply]
      change regularTraceForm ℚ B (b (.inl i) : B) (b (.inr j) : B) = 0
      rw [hz, hs]
      exact (bS j).property.2 (bZ i) (bZ i).property.1
    · simp only [Matrix.fromBlocks_apply₂₁, LinearMap.BilinForm.toMatrix_apply, Matrix.zero_apply]
      change regularTraceForm ℚ B (b (.inr i) : B) (b (.inl j) : B) = 0
      rw [hs, hz, (regularTraceForm_isSymm ℚ B).eq]
      exact (bS i).property.2 (bZ j) (bZ j).property.1
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.BilinForm.toMatrix_apply]
      change regularTraceForm ℚ B (b (.inr i) : B) (b (.inr j) : B) =
        regularTraceForm ℚ B (bS i) (bS j)
      rw [hs, hs]
  rw [he, Matrix.det_fromBlocks_zero₁₂]

/-- The trace pairing on the central similitude Lie subspace is nondegenerate. -/
theorem rationalCentralSimilitudeTraceForm_nondegenerate :
    σ.rationalCentralSimilitudeTraceForm.Nondegenerate := by
  let bZ := Module.finBasis ℚ Z
  let bS := Module.finBasis ℚ S
  have hn := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    ((bZ.prod bS).map σ.rationalSimilitudeLieSumEquiv)).mp σ.lieAlgebraTraceForm_nondegenerate
  rw [σ.det_lieAlgebraTraceForm_prod, mul_ne_zero_iff] at hn
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bZ).mpr hn.1

section ScalarExtension

attribute [local instance] LieRing.ofAssociativeRing

variable (F : Type) [Field F] [Algebra ℚ F]

local notation "A" => F ⊗[ℚ] B

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
private theorem baseChange_sup (P Q : Submodule ℚ B) :
    (P ⊔ Q).baseChange F = P.baseChange F ⊔ Q.baseChange F := by
  refine le_antisymm ?_ (sup_le (Submodule.baseChange_mono F le_sup_left)
    (Submodule.baseChange_mono F le_sup_right))
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [TensorProduct.mk_apply, TensorProduct.tmul_add]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 hy,
    _, Submodule.tmul_mem_baseChange_of_mem 1 hz, rfl⟩

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
private theorem disjoint_baseChange {P Q : Submodule ℚ B} (h : Disjoint P Q) :
    Disjoint (P.baseChange F) (Q.baseChange F) := by
  have hi : Injective (P.mkQ ∘ₗ Q.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.disjoint_iff_comap_eq_bot.mp h.symm
  have hiF : Injective ((P.mkQ ∘ₗ Q.subtype).baseChange F) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) _ hi
  rw [LinearMap.baseChange_comp] at hiF
  have hk : LinearMap.ker (P.mkQ.baseChange F) = P.baseChange F := by
    change LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor F F P.mkQ) =
      P.baseChange F
    rw [Module.Flat.ker_lTensor_eq F F P.mkQ, Submodule.ker_mkQ]
    rfl
  refine Submodule.disjoint_def.mpr fun x hp hq => ?_
  obtain ⟨y, rfl⟩ := hq
  have hp' : Q.subtype.baseChange F y ∈ LinearMap.ker (P.mkQ.baseChange F) :=
    hk.symm ▸ hp
  have hy : (P.mkQ.baseChange F ∘ₗ Q.subtype.baseChange F) y = 0 :=
    LinearMap.mem_ker.mp hp'
  rw [show y = 0 from hiF (hy.trans (map_zero _).symm), map_zero]

/-- Addition gives the central and special unitary coordinates over an extension field. -/
def similitudeLieSumEquiv :
    ((Z).baseChange F × (S).baseChange F) ≃ₗ[F] (σ.baseChange F).similitudeLieAlgebra :=
  sumEquiv
    (disjoint_baseChange F (σ.disjoint_rationalCenter_specialUnitaryLie.mono_left inf_le_left))
    (by rw [← baseChange_sup, rationalCentralSimilitudeLie,
      σ.rationalCenter_sup_specialUnitaryLie_eq_lieAlgebra, σ.lieAlgebra_baseChange])

@[simp]
theorem coe_similitudeLieSumEquiv (x : (Z).baseChange F × (S).baseChange F) :
    (σ.similitudeLieSumEquiv F x : A) = (x.1 : A) + (x.2 : A) := rfl

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- Vectors in the extended central summand commute with the whole extended algebra. -/
theorem commute_of_mem_baseChange_rationalCentralSimilitudeLie
    {z : A} (hz : z ∈ (Z).baseChange F) (x : A) : Commute z x := by
  have hc : (Z).baseChange F ≤ (Subalgebra.center F A).toSubmodule := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ Subalgebra.center ℚ B := ha.1
    change (1 : F) ⊗ₜ[ℚ] a ∈ Subalgebra.center F A
    apply Subalgebra.mem_center_iff.mpr
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [Subalgebra.mem_center_iff.mp ha' b]
    | add y w hy hw => simp only [add_mul, mul_add, hy, hw]
  have hz' : z ∈ Subalgebra.center F A := hc hz
  exact (Subalgebra.mem_center_iff.mp hz' x).symm

end ScalarExtension

end Langlands.Shimura.AlgebraInvolution
