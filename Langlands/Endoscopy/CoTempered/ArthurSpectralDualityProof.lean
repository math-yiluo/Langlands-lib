import Langlands.Endoscopy.CoTempered.ArthurSpectralDuality
import Langlands.Endoscopy.GenericIntertwining.WeilDeligneProductProof
import Langlands.Endoscopy.GenericIntertwining.LambdaPowersProof
import Langlands.Correspondence.ArithmeticPairEpsilonExistenceProof

/-!
# Proof of the spectral duality of the two grades of a maximal reflection
-/

noncomputable section

open scoped ComplexConjugate

universe u uG uV uW

namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Coordinates on the target of an antilinear bijection: the conjugates of the
coordinates of the preimage. -/
def conjugateCoordinates {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (f : V ≃ₛₗ[starRingEnd ℂ] W) : W ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := conj (v.repr (f.symm x) i)
  invFun c := f (v.equivFun.symm fun i => conj (c i))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp only [LinearEquiv.map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_conj, RingHom.id_apply, Pi.smul_apply]
  left_inv x := by
    have h : (fun i => conj (conj (v.repr (f.symm x) i))) = v.equivFun (f.symm x) := by
      ext i
      simp
    simp only [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv c := by
    ext i
    simp only [LinearEquiv.symm_apply_apply]
    change conj (v.equivFun (v.equivFun.symm _) i) = _
    simp only [LinearEquiv.apply_symm_apply, Complex.conj_conj]

theorem conjugateMatrices_of_antilinear [Module.Finite ℂ V]
    (f : V ≃ₛₗ[starRingEnd ℂ] W) (g : Module.End ℂ V) (g' : Module.End ℂ W)
    (h : ∀ x, f (g x) = g' (f x)) : ConjugateMatrices g g' := by
  let v := Module.finBasis ℂ V
  let w := Module.Basis.ofEquivFun (conjugateCoordinates v f)
  have hw (j : Fin (Module.finrank ℂ V)) : w j = f (v j) := by
    have hc : (fun i => conj ((Pi.single j (1 : ℂ) : Fin _ → ℂ) i)) = Pi.single j 1 := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [show w j = (conjugateCoordinates v f).symm (Pi.single j 1) by
      simp only [w, Module.Basis.coe_ofEquivFun]]
    change f (v.equivFun.symm fun i => conj ((Pi.single j (1 : ℂ) : Fin _ → ℂ) i)) = f (v j)
    rw [hc]
    simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
  refine ⟨Module.finrank ℂ V, v, w, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, hw, ← h]
  simp [w, conjugateCoordinates]

theorem det_eq_conj_of_conjugateMatrices {f : Module.End ℂ V} {g : Module.End ℂ W}
    (h : ConjugateMatrices f g) : LinearMap.det g = conj (LinearMap.det f) := by
  obtain ⟨n, v, w, hm⟩ := h
  rw [← LinearMap.det_toMatrix w, hm, ← LinearMap.det_toMatrix v, RingHom.map_det]
  rfl

end Linear

section Restriction

open Langlands.LocalFactor

variable {G : Type uG} [Group G] {ν : G →* ℂˣ}
  {A : WeilDeligneRepresentation.{0, uG, uV} ℂ G ν}
  {B : WeilDeligneRepresentation.{0, uG, uW} ℂ G ν}

theorem symm_representation (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x)) (g : G) (y : B) :
    f.symm (B.representation g y) = A.representation g (f.symm y) := by
  apply f.injective
  rw [hw, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem symm_monodromy (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) (y : B) :
    f.symm (B.monodromy y) = A.monodromy (f.symm y) := by
  apply f.injective
  rw [hN, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (I : Subgroup G) [I.Normal]

/-- An antilinear bijection commuting with the actions and the monodromies restricts
to the inertia-fixed monodromy kernels. -/
def kernelAntilinear (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x))
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) :
    A.inertiaKernelRepresentation I ≃ₛₗ[starRingEnd ℂ] B.inertiaKernelRepresentation I where
  toFun x := ⟨⟨f x.val.val, by
      change B.monodromy (f x.val.val) = 0
      rw [← hN, LinearMap.mem_ker.mp x.val.property, map_zero]⟩, fun i => by
      apply Subtype.ext
      change B.representation (i : G) (f x.val.val) = f x.val.val
      rw [← hw]
      exact congrArg f (congrArg Subtype.val (x.property i))⟩
  invFun y := ⟨⟨f.symm y.val.val, by
      change A.monodromy (f.symm y.val.val) = 0
      rw [← symm_monodromy f hN, LinearMap.mem_ker.mp y.val.property, map_zero]⟩, fun i => by
      apply Subtype.ext
      change A.representation (i : G) (f.symm y.val.val) = f.symm y.val.val
      rw [← symm_representation f hw]
      exact congrArg f.symm (congrArg Subtype.val (y.property i))⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add f x.val.val y.val.val))
  map_smul' c x := Subtype.ext (Subtype.ext (f.map_smulₛₗ c x.val.val))
  left_inv x := Subtype.ext (Subtype.ext (f.symm_apply_apply x.val.val))
  right_inv y := Subtype.ext (Subtype.ext (f.apply_symm_apply y.val.val))

theorem kernelAntilinear_operator (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x))
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) (g : G)
    (x : A.inertiaKernelRepresentation I) :
    kernelAntilinear I f hw hN (WeilDeligne.kernelOperator A I g x) =
      WeilDeligne.kernelOperator B I g (kernelAntilinear I f hw hN x) :=
  Subtype.ext (Subtype.ext (hw g x.val.val))

/-- The restriction to the inertia invariants. -/
def invariantsAntilinear (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x)) :
    WeilDeligne.inertiaRepresentation A I ≃ₛₗ[starRingEnd ℂ]
      WeilDeligne.inertiaRepresentation B I where
  toFun x := ⟨f x.val, fun i => by
      change B.representation (i : G) (f x.val) = f x.val
      rw [← hw]
      exact congrArg f (x.property i)⟩
  invFun y := ⟨f.symm y.val, fun i => by
      change A.representation (i : G) (f.symm y.val) = f.symm y.val
      rw [← symm_representation f hw]
      exact congrArg f.symm (y.property i)⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' c x := Subtype.ext (f.map_smulₛₗ c x.val)
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)

theorem invariantsAntilinear_map_kernel (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x))
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) :
    (WeilDeligne.kernelInInvariants A I).map
        ((invariantsAntilinear I f hw : _ ≃ₛₗ[starRingEnd ℂ] _) :
          WeilDeligne.inertiaRepresentation A I →ₛₗ[starRingEnd ℂ]
            WeilDeligne.inertiaRepresentation B I) =
      WeilDeligne.kernelInInvariants B I := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  rw [Submodule.mem_comap, WeilDeligne.mem_kernelInInvariants,
    WeilDeligne.mem_kernelInInvariants]
  change A.monodromy (f.symm y.val) = 0 ↔ B.monodromy y.val = 0
  rw [← symm_monodromy f hN]
  exact LinearEquiv.map_eq_zero_iff f.symm

/-- The induced antilinear bijection of the quotients `V^I / (ker N)^I`. -/
def quotientAntilinear (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x))
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) :
    WeilDeligne.quotientRepresentation A I ≃ₛₗ[starRingEnd ℂ]
      WeilDeligne.quotientRepresentation B I :=
  Submodule.Quotient.equiv _ _ (invariantsAntilinear I f hw)
    (invariantsAntilinear_map_kernel I f hw hN)

theorem quotientAntilinear_operator (f : A ≃ₛₗ[starRingEnd ℂ] B)
    (hw : ∀ g x, f (A.representation g x) = B.representation g (f x))
    (hN : ∀ x, f (A.monodromy x) = B.monodromy (f x)) (g : G)
    (x : WeilDeligne.quotientRepresentation A I) :
    quotientAntilinear I f hw hN (WeilDeligne.quotientOperator A I g x) =
      WeilDeligne.quotientOperator B I g (quotientAntilinear I f hw hN x) := by
  obtain ⟨x, rfl⟩ := (WeilDeligne.kernelInInvariants A I).mkQ_surjective x
  exact congrArg (WeilDeligne.kernelInInvariants B I).mkQ (Subtype.ext (hw g x.val))

end Restriction

section Slope

/-- A function equal to its value at `0` times an integral power `m` of `q^{-s}`
has slope `-m log q` at the centre. -/
theorem exp_slope_of_monomial (f : ℂ → ℂ) {q : ℕ} (hq : 0 < q) (m : ℤ)
    (h : ∀ s, f s = f 0 * RankinSelberg.spectralPoint q s ^ m) (z : ℂ) :
    f (1 / 2 + z) = f (1 / 2) * Complex.exp (((-(m : ℝ) * Real.log q : ℝ) : ℂ) * z) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp (s : ℂ) : RankinSelberg.spectralPoint q s ^ m =
      Complex.exp (m * (Complex.log q * -s)) := by
    rw [RankinSelberg.spectralPoint, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_int_mul]
  have hl : Complex.log (q : ℂ) = ((Real.log q : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg q), Complex.ofReal_natCast]
  rw [h (1 / 2 + z), h (1 / 2), hp, hp, mul_assoc, ← Complex.exp_add, hl]
  congr 2
  push_cast
  ring

theorem spectralPoint_one_zpow_injective {q : ℕ} (hq : 1 < q) {m n : ℤ}
    (h : RankinSelberg.spectralPoint q 1 ^ m = RankinSelberg.spectralPoint q 1 ^ n) :
    m = n := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : RankinSelberg.spectralPoint q 1 = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [RankinSelberg.spectralPoint, Complex.cpow_neg, Complex.cpow_one]
    push_cast
    rfl
  rw [hx, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow] at h
  exact zpow_right_injective₀ (by positivity) (inv_lt_one_of_one_lt₀ hq').ne
    (Complex.ofReal_injective h)

end Slope

section Grades

open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem NonabelianSystem.DeligneHenniart ClassicalReflection MainDiagram
open VirtualRepresentation Correspondence.ArithmeticPairEpsilonExistence

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)

theorem gradeEpsilon_eq (a : BaseGrade F) (z : ℂ) :
    gradeEpsilon μ a z =
      (conditionalEpsilonValue F (normalizedSystem.{u,u} F).val.1
        (normalizedSystem.{u,u} F).val.2 (normalizedSystem.{u,u} F).property
        (baseExtension F) ψ μ.val a.pair a.cont (parameterFrobenius F (baseExtension F)) z : ℂ) :=
  rfl

/-- Tate (3.4.5): the epsilon factor of a grade is its value at `0` times an
integral power of `q^{-s}`. -/
theorem gradeEpsilon_monomial (a : BaseGrade F) :
    ∃ m : ℤ, ∀ s, gradeEpsilon μ a s =
      gradeEpsilon μ a 0 *
        RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality s ^ m :=
  conditionalEpsilonValue_monomial F _ _ (normalizedSystem.{u,u} F).property ψ μ.val
    a.pair a.cont (parameterFrobenius F (baseExtension F))

/-- For contragredient grades the product `ε_a(s) ε_b(1 - s)` is constant. -/
theorem gradeEpsilon_product {a b : BaseGrade F}
    (d : WeilDeligneRepresentation.Equiv a.pair.dual b.pair) :
    ∃ D : ℂ, ∀ s, gradeEpsilon μ a s * gradeEpsilon μ b (1 - s) = D := by
  obtain ⟨w, hw⟩ := exists_reciprocityUnits_eq F (normalizedSystem.{u,u} F).val.1
    (baseExtension F) (-1)
  exact ⟨_, fun s => (Units.val_mul _ _).symm.trans (congrArg Units.val
    (weilDeligneProduct F _ _ (normalizedSystem.{u,u} F).property (baseExtension F) ψ μ w hw
      a.pair b.pair a.cont b.cont d (parameterFrobenius F (baseExtension F)) s))⟩

/-- The Weil–Deligne relations of a reflected pair of grades give conjugate
Frobenius matrices and a common conductor slope. -/
theorem oppositeGrade_of_reflection {a b : BaseGrade F} (h : GradeReflection a b) :
    OppositeGrade μ a b := by
  obtain ⟨⟨d⟩, ⟨c⟩⟩ := h
  refine ⟨conjugateMatrices_of_antilinear
    (kernelAntilinear (inertia F (baseExtension F)) c.toEquiv c.weil c.monodromy) _ _
    (kernelAntilinear_operator (inertia F (baseExtension F)) c.toEquiv c.weil c.monodromy _), ?_⟩
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  obtain ⟨ma, ha⟩ := gradeEpsilon_monomial μ a
  obtain ⟨mb, hb⟩ := gradeEpsilon_monomial μ b
  obtain ⟨D, hD⟩ := gradeEpsilon_product μ d.symm
  have h01 := (hD 0).trans (hD 1).symm
  rw [sub_zero, sub_self, ha 1, hb 1] at h01
  have hne : gradeEpsilon μ a 0 * gradeEpsilon μ b 0 ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hm : ma = mb := by
    refine spectralPoint_one_zpow_injective hq ?_
    apply mul_left_cancel₀ hne
    linear_combination -h01
  subst hm
  exact ⟨_, fun t => exp_slope_of_monomial _ (by omega) ma ha t,
    fun t => exp_slope_of_monomial _ (by omega) ma hb t⟩

theorem norm_eq_one_of_mul_conj {z : ℂ} (h : z * conj z = 1) : ‖z‖ = 1 := by
  rw [Complex.mul_conj, ← Complex.ofReal_one] at h
  have h' := Complex.ofReal_injective h
  rw [Complex.normSq_eq_norm_sq] at h'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp h'

theorem mul_conj_eq_one_of {d d' q q' : ℂ} (hd : conj d = d') (hq : conj q = q')
    (hdd : d * d' = 1) (hqq : q * q' = 1) : d * q * conj (d * q) = 1 := by
  rw [map_mul, hd, hq]
  calc d * q * (d' * q') = (d * d') * (q * q') := by ring
    _ = 1 := by rw [hdd, hqq, one_mul]

/-- At the centre the scalar of the quotient correction is real, so an antilinear
equivalence of pairs conjugates the correction. -/
theorem quotientValue_half_conj {A B : Pair.{u,u} F (baseExtension F)}
    (c : AntilinearPairEquiv A B) :
    conj (quotientValue F (baseExtension F) A (parameterFrobenius F (baseExtension F))
        (1 / 2) : ℂ) =
      quotientValue F (baseExtension F) B (parameterFrobenius F (baseExtension F)) (1 / 2) := by
  rw [quotientValue_det, quotientValue_det]
  have hr (t : ℝ) : conj (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) =
      Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  symm
  apply det_eq_conj_of_conjugateMatrices
  apply conjugateMatrices_of_antilinear
    (quotientAntilinear (inertia F (baseExtension F)) c.toEquiv c.weil c.monodromy)
  intro x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    LinearEquiv.map_smulₛₗ, map_neg, quotientAntilinear_operator, hr]

/-- Under the conjugation law, a grade reflected to its dual and to its conjugate
has root number of modulus one. -/
theorem gradeEpsilon_half_mul_conj (hE : EpsilonConjugationStatement.{u}) {a b : BaseGrade F}
    (h : GradeReflection a b) :
    gradeEpsilon μ a (1 / 2) * conj (gradeEpsilon μ a (1 / 2)) = 1 := by
  obtain ⟨⟨d⟩, ⟨c⟩⟩ := h
  have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have hconj : conj (conditionalDeligneValue F (normalizedSystem.{u,u} F).val.1
      (normalizedSystem.{u,u} F).val.2 (normalizedSystem.{u,u} F).property (baseExtension F) ψ
      μ.val (underlyingClass F (baseExtension F) a.pair a.cont) (1 / 2) : ℂ) =
      (conditionalDeligneValue F (normalizedSystem.{u,u} F).val.1
      (normalizedSystem.{u,u} F).val.2 (normalizedSystem.{u,u} F).property (baseExtension F)
      (oppositeCharacter F (baseExtension F) ψ) μ.val
      (underlyingClass F (baseExtension F) b.pair b.cont) (1 / 2) : ℂ) := by
    have := hE p F _ _ (normalizedSystem.{u,u} F).property (baseExtension F) ψ μ.val
      a.pair.toFiniteRepresentation b.pair.toFiniteRepresentation a.cont b.cont c.toEquiv c.weil
      (1 / 2)
    rw [hhalf] at this
    exact this
  have hd : a.pair.dual.toFiniteRepresentation.IsContinuous :=
    (FiniteRepresentation.isContinuous_dual_iff _).mpr a.cont
  have hb : ExactGrothendieckGroup.continuousDual
      (underlyingClass F (baseExtension F) a.pair a.cont) =
      underlyingClass F (baseExtension F) b.pair b.cont :=
    (ExactGrothendieckGroup.continuousDual_ofRepresentation
      ⟨a.pair.toFiniteRepresentation, a.cont⟩).trans
      (underlyingClass_eq_of_equiv F (baseExtension F) hd b.cont d.symm)
  have hD := congrArg Units.val (constant_mul_opposite_dual F _ _
    (normalizedSystem.{u,u} F).property (baseExtension F) ψ μ
    (underlyingClass F (baseExtension F) a.pair a.cont))
  rw [hb, Units.val_mul, Units.val_one] at hD
  have hQ := congrArg Units.val (quotientValue_mul_dual F (baseExtension F) a.pair a.cont
    (parameterFrobenius F (baseExtension F)) (1 / 2))
  rw [Units.val_mul, Units.val_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    quotientValue_eq_of_equiv F (baseExtension F) d.symm] at hQ
  rw [gradeEpsilon_eq, conditionalEpsilonValue, Units.val_mul]
  exact mul_conj_eq_one_of hconj (quotientValue_half_conj c) hD hQ

theorem fieldLambda_pow_four {E : Extension F}
    (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ)) :
    fieldLambda μ ν ^ 4 = 1 := by
  obtain ⟨w, hw⟩ := exists_reciprocityUnits_eq F (normalizedSystem.{u,u} F).val.1
    (baseExtension F) (-1)
  exact (lambdaPowers F _ _ (normalizedSystem.{u,u} F).property (baseExtension F) E bot_le ψ μ ν
    w hw).2

theorem weylLambda_pow_four (I : InversionFields ψ) : weylLambda μ I ^ 4 = 1 := by
  let K : Subgroup ℂˣ := (powMonoidHom 4 : ℂˣ →* ℂˣ).ker
  have hf {E : Extension F}
      (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ)) :
      fieldLambda μ ν ∈ K :=
    MonoidHom.mem_ker.mpr (fieldLambda_pow_four μ ν)
  have hw : weylLambda μ I ∈ K := by
    refine K.mul_mem (list_prod_mem ?_) (list_prod_mem ?_)
    · intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact hf r.measure
    · intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact K.mul_mem (K.pow_mem (hf _) 2) (K.inv_mem (hf _))
  exact MonoidHom.mem_ker.mp hw

theorem norm_weylLambda (I : InversionFields ψ) : ‖(weylLambda μ I : ℂ)‖ = 1 := by
  have h := congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (weylLambda_pow_four μ I)
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

theorem left_zero_eq (B : ArthurBlock F) (I : InversionFields ψ) :
    B.left μ I 0 = (weylLambda μ I : ℂ)⁻¹ *
      (gradeEpsilon μ B.mixed (1 / 2) * gradeEpsilon μ B.pureGrade (1 / 2)) := by
  show (weylLambda μ I : ℂ)⁻¹ * (halfValue μ B.X B.Y B.T 0 : ℂ) = _
  rw [halfValue, mul_zero, add_zero, Units.val_mul]
  rfl

theorem norm_left (hE : EpsilonConjugationStatement.{u}) {B C : ArthurBlock F}
    (h : ReflectionGrades B C) (I : InversionFields ψ) : ‖B.left μ I 0‖ = 1 := by
  rw [left_zero_eq, norm_mul, norm_inv, norm_mul,
    norm_eq_one_of_mul_conj (gradeEpsilon_half_mul_conj μ hE h.1),
    norm_eq_one_of_mul_conj (gradeEpsilon_half_mul_conj μ hE h.2), norm_weylLambda,
    inv_one, one_mul, one_mul]

end Grades

/-- The local-parameter input for the maximal reflection. -/
theorem arthurSpectralDuality : ArthurSpectralDualityStatement.{u} := by
  intro p _ F ψ μ B C I h
  exact ⟨⟨oppositeGrade_of_reflection μ h.1, oppositeGrade_of_reflection μ h.2⟩,
    fun hE => norm_left μ hE h I⟩

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
