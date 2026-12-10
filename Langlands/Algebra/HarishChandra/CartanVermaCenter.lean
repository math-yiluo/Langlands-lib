import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.HighestWeightVerma

/-! # The central character of a highest-weight Verma module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "tr" => fun a : U => MulOpposite.unop (vermaAntipode a)

@[simp]
theorem vermaAntipode_unop_involutive (a : U) : tr (tr a) = a := by
  have h : (AlgHom.opComm vermaAntipode).comp vermaAntipode = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change tr (tr (ι x)) = ι x
    simp only [vermaAntipode_ι, MulOpposite.unop_op, map_neg, MulOpposite.unop_neg, neg_neg]
  exact DFunLike.congr_fun h a

/-- The antipode restricts to the center of the enveloping algebra. -/
theorem vermaAntipode_unop_mem_center (z : Z) : tr (z : U) ∈ Z := by
  rw [Subalgebra.mem_center_iff]
  intro a
  have hz : tr a * (z : U) = z * tr a := (Subalgebra.mem_center_iff.mp z.2) (tr a)
  have he := congrArg (fun x : U => tr x) hz
  simpa only [map_mul, MulOpposite.unop_mul, vermaAntipode_unop_involutive] using he.symm

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (hC : IsSplitCartan H) (hX : IsRealRegular H X)

include hC hX in
private theorem exists_antipode_sub_mem_vermaIdeal (ν : H →ₗ[ℂ] ℂ) (z : Z) :
    ∃ c : ℂ, tr (z : U) - algebraMap ℂ U c ∈ vermaIdeal H X (-ν) := by
  refine exists_sub_mem_vermaIdeal hC hX (tr (z : U)) (fun h => ?_) (-ν)
  exact sub_eq_zero.mpr ((Subalgebra.mem_center_iff.mp (vermaAntipode_unop_mem_center z)) (ι (h : L)))

/-- The central scalar of a highest-weight Verma module, computed using the
mirror Verma ideal at the negative of the highest weight. -/
def highestWeightVermaCentralCharacter (ν : H →ₗ[ℂ] ℂ) (z : Z) : ℂ :=
  (exists_antipode_sub_mem_vermaIdeal hC hX ν z).choose

theorem antipode_sub_mem_vermaIdeal_centralCharacter (ν : H →ₗ[ℂ] ℂ) (z : Z) :
    tr (z : U) - algebraMap ℂ U (highestWeightVermaCentralCharacter hC hX ν z) ∈
      vermaIdeal H X (-ν) :=
  (exists_antipode_sub_mem_vermaIdeal hC hX ν z).choose_spec

/-- The center acts on the entire Verma quotient through the central scalar. -/
theorem highestWeightVermaAction_center (ν : H →ₗ[ℂ] ℂ) (z : Z)
    (v : U ⧸ vermaIdeal H X (-ν)) :
    highestWeightVermaAction H X ν (z : U) v =
      highestWeightVermaCentralCharacter hC hX ν z • v := by
  let J := vermaIdeal H X (-ν)
  let c := highestWeightVermaCentralCharacter hC hX ν z
  obtain ⟨a, rfl⟩ := J.mkQ_surjective v
  rw [highestWeightVermaAction_apply_mk]
  change J.mkQ (a * tr (z : U)) = c • J.mkQ a
  have hz := (Subalgebra.mem_center_iff.mp (vermaAntipode_unop_mem_center z)) a
  apply sub_eq_zero.mp
  rw [hz, ← map_smul, Algebra.smul_def, ← map_sub, ← sub_mul]
  exact (Submodule.Quotient.mk_eq_zero J).mpr
    (vermaIdeal_mul_mem X (-ν) (antipode_sub_mem_vermaIdeal_centralCharacter hC hX ν z) a)

/-- A highest-weight vector in any module has the same central scalars as the
Verma quotient at that highest weight. -/
theorem highestWeightVector_center {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ν : H →ₗ[ℂ] ℂ) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)
    (hpos : ∀ x ∈ positiveRootSubmodule H X, ρ x v = 0)
    (hν : ∀ h : H, ρ (h : L) v = ν h • v) (z : Z) :
    UniversalEnvelopingAlgebra.lift ℂ ρ (z : U) v =
      highestWeightVermaCentralCharacter hC hX ν z • v := by
  let T := UniversalEnvelopingAlgebra.lift ℂ ρ
  let E : U →ₗ[ℂ] V :=
    { toFun := fun a => T (tr a) v
      map_add' := fun a b => by simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply]
      map_smul' := fun c a => by
        simp only [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hvan : vermaIdeal H X (-ν) ≤ LinearMap.ker E := by
    rw [vermaIdeal, sup_le_iff, generatorRightIdeal, cartanShiftSpan]
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, a, rfl⟩
      apply LinearMap.mem_ker.mpr
      change T (tr (ι x * a)) v = 0
      simp only [map_mul, MulOpposite.unop_mul, vermaAntipode_ι, MulOpposite.unop_op,
        Module.End.mul_apply, map_neg, UniversalEnvelopingAlgebra.lift_ι_apply,
        LinearMap.neg_apply, hpos x hx, neg_zero, map_zero, T]
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, a, rfl⟩
      apply LinearMap.mem_ker.mpr
      change T (tr ((ι (h : L) - algebraMap ℂ U ((-ν) h)) * a)) v = 0
      simp only [map_mul, MulOpposite.unop_mul, map_sub, MulOpposite.unop_sub, vermaAntipode_ι,
        MulOpposite.unop_op, AlgHom.commutes, MulOpposite.algebraMap_apply, Module.End.mul_apply,
        LinearMap.sub_apply, map_neg, MulOpposite.unop_neg, UniversalEnvelopingAlgebra.lift_ι_apply,
        LinearMap.neg_apply, hν, T, Module.algebraMap_end_apply, sub_self, map_zero]
  have he := LinearMap.mem_ker.mp (hvan (antipode_sub_mem_vermaIdeal_centralCharacter hC hX ν z))
  change T (tr (tr (z : U) - algebraMap ℂ U (highestWeightVermaCentralCharacter hC hX ν z))) v = 0 at he
  simpa only [map_sub, MulOpposite.unop_sub, vermaAntipode_unop_involutive, AlgHom.commutes,
    MulOpposite.algebraMap_apply, MulOpposite.unop_op, LinearMap.sub_apply,
    Module.algebraMap_end_apply, sub_eq_zero, T] using he

/-- The shift by the half-sum of positive roots identifies the central
characters computed in different chambers. -/
theorem WeightBasis.highestWeightVermaCentralCharacter_shift_eq (B : WeightBasis H)
    {X' : H} (hX' : IsRealRegular H X') (lam : H →ₗ[ℂ] ℂ) (z : Z) :
    highestWeightVermaCentralCharacter hC hX (lam - B.rho X) z =
      highestWeightVermaCentralCharacter hC hX' (lam - B.rho X') z := by
  apply eq_of_sub_mem_vermaIdeal hC hX' (-(lam - B.rho X')) (tr (z : U))
  · have h := antipode_sub_mem_vermaIdeal_centralCharacter hC hX (lam - B.rho X) z
    rw [neg_sub, sub_eq_add_neg, add_comm] at h ⊢
    exact B.sub_mem_vermaIdeal_rho hC hX hX' (-lam) (vermaAntipode_unop_mem_center z) h
  · exact antipode_sub_mem_vermaIdeal_centralCharacter hC hX' (lam - B.rho X') z

end Langlands.Algebra.HarishChandra
