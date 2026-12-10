import Langlands.Algebra.HarishChandra.SplitCartanVerma

/-! # Highest-weight vectors from the mirror Verma ideal -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

private def rightQuotientMul {A : Type*} [Ring A] [Algebra ℂ A]
    (J : Submodule ℂ A) (hJ : ∀ a ∈ J, ∀ b : A, a * b ∈ J)
    (b : A) : Module.End ℂ (A ⧸ J) :=
  J.liftQ (J.mkQ.comp (LinearMap.mulRight ℂ b))
    (fun a ha => (Submodule.Quotient.mk_eq_zero J).mpr (hJ a ha b))

private theorem rightQuotientMul_mk {A : Type*} [Ring A] [Algebra ℂ A]
    (J : Submodule ℂ A) (hJ : ∀ a ∈ J, ∀ b : A, a * b ∈ J) (a b : A) :
    rightQuotientMul J hJ b (J.mkQ a) = J.mkQ (a * b) :=
  rfl

private def rightQuotientAction {A : Type*} [Ring A] [Algebra ℂ A]
    (J : Submodule ℂ A) (hJ : ∀ a ∈ J, ∀ b : A, a * b ∈ J) :
    Aᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (A ⧸ J) where
  toFun b := rightQuotientMul J hJ b.unop
  map_one' := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    simp only [rightQuotientMul_mk, MulOpposite.unop_one, mul_one, Module.End.one_apply]
  map_mul' b c := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    simp only [rightQuotientMul_mk, Module.End.mul_apply, MulOpposite.unop_mul, mul_assoc]
  map_zero' := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    simp only [rightQuotientMul_mk, MulOpposite.unop_zero, mul_zero, map_zero, LinearMap.zero_apply]
  map_add' b c := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    simp only [rightQuotientMul_mk, MulOpposite.unop_add, mul_add, map_add, LinearMap.add_apply]
  commutes' c := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    simp only [rightQuotientMul_mk, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Module.algebraMap_end_apply]
    rw [← Algebra.commutes c a, ← Algebra.smul_def, map_smul]

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private def antipodeGenerators : L →ₗ⁅ℂ⁆ Uᵐᵒᵖ where
  toLinearMap := (MulOpposite.opLinearEquiv (R := ℂ) (M := U)).toLinearMap.comp
    (-(UniversalEnvelopingAlgebra.ι ℂ (L := L)).toLinearMap)
  map_lie' {x y} := by
    change MulOpposite.op (-ι ⁅x, y⁆) = ⁅MulOpposite.op (-ι x), MulOpposite.op (-ι y)⁆
    simp only [LieRing.of_associative_ring_bracket, LieHom.map_lie, ← MulOpposite.op_mul,
      ← MulOpposite.op_sub, neg_mul_neg, neg_sub]

private def antipode : U →ₐ[ℂ] Uᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift ℂ antipodeGenerators

private theorem antipode_ι (x : L) : antipode (ι x) = MulOpposite.op (-ι x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ antipodeGenerators x

private theorem commutatorMap_unop_antipode_eq_zero
    (z : Subalgebra.center ℂ U) (x : L) :
    commutatorMap x (antipode (z : U)).unop = 0 := by
  have hz : (ι x) * (z : U) = (z : U) * (ι x) := (Subalgebra.mem_center_iff.mp z.property) _
  have ht := congrArg (fun a : U => (antipode a).unop) hz
  simp only [map_mul, MulOpposite.unop_mul, antipode_ι, MulOpposite.unop_op, mul_neg,
    neg_mul, neg_inj] at ht
  exact sub_eq_zero.mpr ht.symm

/-- The left enveloping action on the mirror Verma quotient. It acts through
right multiplication by the antipode, with the right ideal at parameter `-ν`. -/
def highestWeightVermaAction (H : LieSubalgebra ℂ L) (X : H) (ν : H →ₗ[ℂ] ℂ) :
    U →ₐ[ℂ] Module.End ℂ (U ⧸ vermaIdeal H X (-ν)) :=
  (rightQuotientAction (vermaIdeal H X (-ν))
    (fun _ ha b => vermaIdeal_mul_mem X (-ν) ha b)).comp antipode

/-- The mirror Verma quotient, with negative right multiplication on the Lie
generators, contains a highest-weight vector with scalar action of the center. -/
theorem SortedWeightBasis.exists_highestWeightModule
    {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (ν : H →ₗ[ℂ] ℂ) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (π : L →ₗ⁅ℂ⁆ Module.End ℂ W) (w : W) (χ : Subalgebra.center ℂ U → ℂ),
        w ≠ 0 ∧
        (∀ x ∈ positiveRootSubmodule H X, π x w = 0) ∧
        (∀ h : H, π h w = ν h • w) ∧
        ∀ z : Subalgebra.center ℂ U, UniversalEnvelopingAlgebra.lift ℂ π z w = χ z • w := by
  classical
  let J := vermaIdeal H X (-ν)
  let hJ (a : U) (ha : a ∈ J) (b : U) := vermaIdeal_mul_mem X (-ν) ha b
  let T := highestWeightVermaAction H X ν
  let π := T.toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ (L := L))
  let w := J.mkQ (1 : U)
  have hT : UniversalEnvelopingAlgebra.lift ℂ π = T := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ π (ι x) = T (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have happly (a : U) : T a w = J.mkQ (antipode a).unop := by
    change rightQuotientMul J hJ (antipode a).unop (J.mkQ 1) = _
    rw [rightQuotientMul_mk, one_mul]
  have hg (x : L) : π x w = J.mkQ (-ι x) := by
    change T (ι x) w = _
    rw [happly, antipode_ι, MulOpposite.unop_op]
  have hscalar (z : Subalgebra.center ℂ U) :
      ∃ s : ℂ, (antipode (z : U)).unop - algebraMap ℂ U s ∈ J := by
    obtain ⟨P, hP⟩ := exists_polynomial_sub_mem_basisVermaIdeal B.b B.w B.lie_eq X B.zero
      B.antitone (antipode (z : U)).unop (fun h => commutatorMap_unop_antipode_eq_zero z h)
      (B.param (-ν)) 0
    refine ⟨P.eval 0, ?_⟩
    change (antipode (z : U)).unop - algebraMap ℂ U (P.eval 0) ∈ vermaIdeal H X (-ν)
    rw [← B.basisVermaIdeal_eq hab]
    simpa only [zero_smul, add_zero] using hP 0
  choose χ hχ using hscalar
  refine ⟨U ⧸ J, inferInstance, inferInstance, π, w, χ, ?_, ?_, ?_, ?_⟩
  · intro hw
    have hmem : algebraMap ℂ U 1 ∈ J := by
      rw [map_one]
      exact (Submodule.Quotient.mk_eq_zero J).mp hw
    change algebraMap ℂ U 1 ∈ vermaIdeal H X (-ν) at hmem
    rw [← B.basisVermaIdeal_eq hab] at hmem
    exact one_ne_zero (eq_zero_of_algebraMap_mem_basisVermaIdeal B.b B.w X B.zero B.antitone
      B.lie_eq _ 1 hmem)
  · intro x hx
    rw [hg]
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    apply J.neg_mem
    simpa only [mul_one] using positive_mul_mem_vermaIdeal X (-ν) hx (1 : U)
  · intro h
    have hh : ι (h : L) - algebraMap ℂ U ((-ν) h) ∈ J := by
      simpa only [mul_one] using cartan_mul_mem_vermaIdeal X (-ν) h (1 : U)
    have he : J.mkQ (ι (h : L)) = J.mkQ (algebraMap ℂ U ((-ν) h)) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero J).mpr hh
    rw [hg, map_neg, he, LinearMap.neg_apply, Algebra.algebraMap_eq_smul_one, map_smul, neg_smul,
      neg_neg]
  · intro z
    rw [hT, happly, ← show J.mkQ (algebraMap ℂ U (χ z)) = χ z • w from by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hχ z)

end Langlands.Algebra.HarishChandra
