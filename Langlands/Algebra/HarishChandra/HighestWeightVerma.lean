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

/-- The enveloping algebra antipode, sending Lie generators to their negatives
in the opposite algebra. -/
def vermaAntipode : U →ₐ[ℂ] Uᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift ℂ antipodeGenerators

theorem vermaAntipode_ι (x : L) : vermaAntipode (ι x) = MulOpposite.op (-ι x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ antipodeGenerators x

private theorem antipode_unop_involutive :
    Function.Involutive (fun a : U => (vermaAntipode a).unop) := by
  let e := (AlgEquiv.opOp ℂ U).symm
  let ψ := e.toAlgHom.comp ((AlgHom.op (vermaAntipode (L := L))).comp vermaAntipode)
  have hψ : ψ = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (vermaAntipode (vermaAntipode (ι x)).unop).unop = ι x
    rw [vermaAntipode_ι, MulOpposite.unop_op, map_neg, vermaAntipode_ι,
      MulOpposite.unop_neg, MulOpposite.unop_op, neg_neg]
  exact fun a => DFunLike.congr_fun hψ a

private theorem commutatorMap_unop_antipode_eq_zero
    (z : Subalgebra.center ℂ U) (x : L) :
    commutatorMap x (vermaAntipode (z : U)).unop = 0 := by
  have hz : (ι x) * (z : U) = (z : U) * (ι x) := (Subalgebra.mem_center_iff.mp z.property) _
  have ht := congrArg (fun a : U => (vermaAntipode a).unop) hz
  simp only [map_mul, MulOpposite.unop_mul, vermaAntipode_ι, MulOpposite.unop_op, mul_neg,
    neg_mul, neg_inj] at ht
  exact sub_eq_zero.mpr ht.symm

/-- The left enveloping action on the mirror Verma quotient. It acts through
right multiplication by the vermaAntipode, with the right ideal at parameter `-ν`. -/
def highestWeightVermaAction (H : LieSubalgebra ℂ L) (X : H) (ν : H →ₗ[ℂ] ℂ) :
    U →ₐ[ℂ] Module.End ℂ (U ⧸ vermaIdeal H X (-ν)) :=
  (rightQuotientAction (vermaIdeal H X (-ν))
    (fun _ ha b => vermaIdeal_mul_mem X (-ν) ha b)).comp vermaAntipode

/-- On quotient classes the left action multiplies on the right by the antipode. -/
theorem highestWeightVermaAction_apply_mk (H : LieSubalgebra ℂ L) (X : H)
    (ν : H →ₗ[ℂ] ℂ) (u a : U) :
    highestWeightVermaAction H X ν u ((vermaIdeal H X (-ν)).mkQ a) =
      (vermaIdeal H X (-ν)).mkQ (a * (vermaAntipode u).unop) :=
  rfl

variable {H : LieSubalgebra ℂ L} {X : H}

private theorem SortedWeightBasis.exists_highestWeightScalar
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (z : Subalgebra.center ℂ U) :
    ∃ c : ℂ, (vermaAntipode (z : U)).unop - algebraMap ℂ U c ∈ vermaIdeal H X (-ν) := by
  obtain ⟨P, hP⟩ := exists_polynomial_sub_mem_basisVermaIdeal B.b B.w B.lie_eq X B.zero
    B.antitone (vermaAntipode (z : U)).unop (fun h => commutatorMap_unop_antipode_eq_zero z h)
    (B.param (-ν)) 0
  refine ⟨P.eval 0, ?_⟩
  rw [← B.basisVermaIdeal_eq hab]
  simpa only [zero_smul, add_zero] using hP 0

private def SortedWeightBasis.highestWeightScalar
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (z : Subalgebra.center ℂ U) : ℂ :=
  (B.exists_highestWeightScalar hab ν z).choose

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
  have happly (a : U) : T a w = J.mkQ (vermaAntipode a).unop := by
    change rightQuotientMul J hJ (vermaAntipode a).unop (J.mkQ 1) = _
    rw [rightQuotientMul_mk, one_mul]
  have hg (x : L) : π x w = J.mkQ (-ι x) := by
    change T (ι x) w = _
    rw [happly, vermaAntipode_ι, MulOpposite.unop_op]
  let χ := B.highestWeightScalar hab ν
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
    exact (Submodule.Quotient.mk_eq_zero J).mpr (B.exists_highestWeightScalar hab ν z).choose_spec

private theorem SortedWeightBasis.lift_apply_eq_highestWeightScalar_smul
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V)
    (hkill : ∀ x ∈ positiveRootSubmodule H X, π x w = 0)
    (hweight : ∀ h : H, π h w = ν h • w) (z : Subalgebra.center ℂ U) :
    UniversalEnvelopingAlgebra.lift ℂ π z w = B.highestWeightScalar hab ν z • w := by
  let T := UniversalEnvelopingAlgebra.lift ℂ π
  let a := (MulOpposite.opLinearEquiv (R := ℂ) (M := U)).symm.toLinearMap.comp vermaAntipode.toLinearMap
  let f := LinearMap.applyₗ (R := ℂ) w ∘ₗ T.toLinearMap ∘ₗ a
  have hf (u : U) : f u = T (vermaAntipode u).unop w := rfl
  have hfι (x : L) : f (ι x) = -(π x w) := by
    rw [hf, vermaAntipode_ι, MulOpposite.unop_op, map_neg, LinearMap.neg_apply]
    change -(UniversalEnvelopingAlgebra.lift ℂ π (ι x) w) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  have hfscalar (c : ℂ) : f (algebraMap ℂ U c) = c • w := by
    rw [hf, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgHom.commutes, Module.algebraMap_end_apply]
  have hright : ∀ u ∈ f.ker, ∀ b : U, u * b ∈ f.ker := by
    intro u hu b
    rw [LinearMap.mem_ker, hf] at hu ⊢
    rw [map_mul, MulOpposite.unop_mul, map_mul, Module.End.mul_apply, hu, map_zero]
  have hk : ∀ x ∈ positiveRootSubmodule H X, 1 * ι x ∈ f.ker := by
    intro x hx
    rw [one_mul, LinearMap.mem_ker, hfι, hkill x hx, neg_zero]
  have hw : ∀ h : H, 1 * (ι (h : L) - algebraMap ℂ U ((-ν) h)) ∈ f.ker := by
    intro h
    rw [one_mul, LinearMap.mem_ker, map_sub, hfι, hfscalar, hweight, LinearMap.neg_apply,
      neg_smul, sub_self]
  have hr := mul_mem_of_mem_vermaIdeal X (-ν) f.ker hright 1 hk hw
    (B.exists_highestWeightScalar hab ν z).choose_spec
  have hz : (vermaAntipode (vermaAntipode (z : U)).unop).unop = (z : U) :=
    antipode_unop_involutive (z : U)
  rw [one_mul, LinearMap.mem_ker, map_sub, hfscalar, sub_eq_zero, hf, hz] at hr
  exact hr

/-- The central character attached to the highest weight for the chosen chamber. -/
def SortedWeightBasis.highestWeightCharacter
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ) :
    Subalgebra.center ℂ U →ₐ[ℂ] ℂ := by
  let χ := B.highestWeightScalar hab ν
  have hlaws :
      χ 1 = 1 ∧ (∀ z y, χ (z * y) = χ z * χ y) ∧ χ 0 = 0 ∧
      (∀ z y, χ (z + y) = χ z + χ y) ∧ ∀ c, χ (algebraMap ℂ _ c) = algebraMap ℂ ℂ c := by
    obtain ⟨V, _, _, π, w, -, hw, hkill, hweight, -⟩ := B.exists_highestWeightModule hab ν
    let T := UniversalEnvelopingAlgebra.lift ℂ π
    have hact (z : Subalgebra.center ℂ U) : T z w = χ z • w :=
      B.lift_apply_eq_highestWeightScalar_smul hab ν π w hkill hweight z
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply smul_left_injective ℂ hw
      change χ 1 • w = (1 : ℂ) • w
      rw [← hact]
      simp
    · intro z y
      apply smul_left_injective ℂ hw
      change χ (z * y) • w = (χ z * χ y) • w
      rw [← hact, Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hact y, map_smul,
        hact z, smul_smul, mul_comm]
    · apply smul_left_injective ℂ hw
      change χ 0 • w = (0 : ℂ) • w
      rw [← hact]
      simp
    · intro z y
      apply smul_left_injective ℂ hw
      change χ (z + y) • w = (χ z + χ y) • w
      rw [← hact, Subalgebra.coe_add, map_add, LinearMap.add_apply, hact, hact, add_smul]
    · intro c
      apply smul_left_injective ℂ hw
      change χ (algebraMap ℂ _ c) • w = (algebraMap ℂ ℂ c) • w
      rw [← hact]
      simp [T, AlgHom.commutes, Module.algebraMap_end_apply]
  exact {
    toFun := χ
    map_one' := hlaws.1
    map_mul' := hlaws.2.1
    map_zero' := hlaws.2.2.1
    map_add' := hlaws.2.2.2.1
    commutes' := hlaws.2.2.2.2 }

/-- Every highest-weight vector with this weight has the same scalar action of the center. -/
theorem SortedWeightBasis.lift_apply_eq_highestWeightCharacter_smul
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V)
    (hkill : ∀ x ∈ positiveRootSubmodule H X, π x w = 0)
    (hweight : ∀ h : H, π h w = ν h • w) (z : Subalgebra.center ℂ U) :
    UniversalEnvelopingAlgebra.lift ℂ π z w = B.highestWeightCharacter hab ν z • w :=
  B.lift_apply_eq_highestWeightScalar_smul hab ν π w hkill hweight z

end Langlands.Algebra.HarishChandra
