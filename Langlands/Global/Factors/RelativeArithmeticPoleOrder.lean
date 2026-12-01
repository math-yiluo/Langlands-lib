import Langlands.Global.Factors.RelativePairLFactorExact
import Langlands.Global.Factors.RelativePoleOrderAnalytic
import Langlands.LocalFactor.UnitaryArithmeticPair
import Langlands.LocalFactor.UnitaryWeilDeligne
import Langlands.Correspondence.LowerRankWeilFactor
import Langlands.VirtualRepresentation.Weil.LocalUnitaryOperations
import Langlands.VirtualRepresentation.Weil.ExactOperations
import Langlands.Weil.Representation.UnitaryProof
import Langlands.Weil.Representation.TwistClasses
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Invariants

/-!
# Pole orders at `s = 0` of arithmetic pair L-factors of unitary Weil classes

For irreducible unitary continuous representations `A`, `B` of the local Weil group,
the arithmetic pair L-factor `L(s, A ⊗ B) = det(1 - Φ q^(-s) | (A ⊗ B)^I)^(-1)` has a
pole at `s = 0` of order `dim Hom_W(A^∨, B)`, that is `1` if `B ≅ A^∨` and `0`
otherwise. Geometric Frobenius acts unitarily on `(A ⊗ B)^I`, so the multiplicity of
its eigenvalue `1` is the dimension of the fixed space, and a vector fixed by inertia
and by Frobenius is fixed by the whole Weil group. Extended bilinearly: the order at
`X = 1` of the virtual pair L-factor `L(s, x ⊗ y)` is minus the pairing of `x` with
the dual of `y`.
-/

noncomputable section

set_option autoImplicit false

universe uF uV

open Polynomial

namespace Langlands.Global.PoleComparison

/-! ### Linear algebra -/

/-- Reversing a polynomial does not change the multiplicity of the root `1`. -/
theorem rootMultiplicity_one_reverse (p : ℂ[X]) :
    p.reverse.rootMultiplicity 1 = p.rootMultiplicity 1 := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  set m := p.rootMultiplicity 1
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hpq
    exact hp hpq
  have hrevX : (X - C (1 : ℂ)).reverse = C (-1) * (X - C 1) := by
    have h1 : (X - C (1 : ℂ)) = X + C (-1) := by
      rw [sub_eq_add_neg, ← C_neg]
    rw [h1, reverse_add_C, natDegree_X, pow_one]
    have h1rev : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
    have hX : (X : ℂ[X]).reverse = 1 := by
      rw [show (X : ℂ[X]) = 1 * X by ring, reverse_mul_X, h1rev]
    rw [hX, C_neg, C_1]
    ring
  have hpow : ∀ n : ℕ, ((X - C (1 : ℂ)) ^ n).reverse = C ((-1) ^ n) * (X - C 1) ^ n := by
    intro n
    induction n with
    | zero => simpa using reverse_C (1 : ℂ)
    | succ n ih =>
      rw [pow_succ, reverse_mul_of_domain, ih, hrevX, pow_succ, C_mul]
      ring
  have hq1 : ¬ q.reverse.IsRoot 1 := by
    intro h
    apply hq
    rw [dvd_iff_isRoot]
    let : Invertible (1 : ℂ) := invertibleOne
    have h' : eval₂ (RingHom.id ℂ) (⅟(1 : ℂ)) q.reverse = 0 := by
      rw [invOf_one, eval₂_id]
      exact h
    rw [eval₂_reverse_eq_zero_iff, eval₂_id] at h'
    exact h'
  have hqrev0 : q.reverse ≠ 0 := by
    rw [Ne, reverse_eq_zero]
    exact hq0
  have hC : C ((-1 : ℂ) ^ m) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  conv_lhs => rw [hpq]
  rw [reverse_mul_of_domain, hpow, mul_assoc,
    rootMultiplicity_mul (mul_ne_zero hC (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1))
      hqrev0)),
    rootMultiplicity_C, zero_add,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) hqrev0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hq1, add_zero]

/-- For an operator preserving a positive form, generalized and ordinary eigenvectors
for the eigenvalue `1` agree. -/
theorem maxGenEigenspace_one_eq_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (h : InnerProductSpace.Core ℂ V)
    (hT : ∀ v w, h.inner (T v) (T w) = h.inner v w) :
    T.maxGenEigenspace 1 = T.eigenspace 1 := by
  -- If `T w = w` and `w = T v - v`, then `w = 0`.
  have key : ∀ v : V, T (T v - v) = T v - v → T v - v = 0 := by
    intro v hw
    set w := T v - v with hwdef
    have hsub : h.inner (T v - v) w = h.inner (T v) w - h.inner v w := by
      rw [sub_eq_add_neg, h.add_left, ← neg_one_smul ℂ v, h.smul_left]
      simp only [map_neg, map_one, neg_mul, one_mul]
      ring
    have hww : h.inner w w = 0 := by
      calc h.inner w w = h.inner (T v - v) w := by rw [hwdef]
        _ = h.inner (T v) w - h.inner v w := hsub
        _ = h.inner (T v) (T w) - h.inner v w := by rw [hw]
        _ = 0 := by rw [hT, sub_self]
    exact h.definite w hww
  have hind : ∀ k : ℕ, ∀ v : V, ((T - (1 : ℂ) • 1) ^ k) v = 0 → T v = v := by
    intro k
    induction k with
    | zero =>
      intro v hk
      simp only [pow_zero, Module.End.one_apply] at hk
      simp [hk]
    | succ k ih =>
      intro v hk
      rw [pow_succ, Module.End.mul_apply] at hk
      have h1 := ih _ hk
      have h2 : T (T v - v) = T v - v := by
        simpa only [LinearMap.sub_apply, LinearMap.smul_apply, one_smul,
          Module.End.one_apply] using h1
      exact sub_eq_zero.mp (key v h2)
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact hind k v hk
  · exact (T.eigenspace_le_genEigenspace (by norm_num : (0 : ℕ) < 1)).trans
      (T.genEigenspace_le_maximal 1 1)

/-- For an operator preserving a positive form, the multiplicity of the root `1` of
its Euler polynomial `det(1 - X T)` is the dimension of its fixed space. -/
theorem rootMultiplicity_one_eulerPolynomial_of_preserves_positive_form {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : InnerProductSpace.Core ℂ V)
    (hT : ∀ v w, h.inner (T v) (T w) = h.inner v w) :
    (LocalFactor.eulerPolynomial T).rootMultiplicity 1 = Module.finrank ℂ (T.eigenspace 1) := by
  unfold LocalFactor.eulerPolynomial
  rw [rootMultiplicity_one_reverse, ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_one_eq_eigenspace T h hT]

open scoped Classical in
/-- Schur's lemma: between finite-dimensional irreducible complex representations,
the space of intertwining maps has dimension `1` if they are equivalent and `0`
otherwise. -/
theorem finrank_intertwiningMap_eq {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    [σ.IsIrreducible] :
    Module.finrank ℂ (ρ.IntertwiningMap σ) = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨e⟩ := h
    let Φ : ρ.IntertwiningMap σ ≃ₗ[ℂ] ρ.IntertwiningMap ρ :=
      { toFun := fun f => e.symm.toIntertwiningMap.comp f
        invFun := fun g => e.toIntertwiningMap.comp g
        map_add' := fun f g => by
          apply Representation.IntertwiningMap.ext
          ext v
          simp
        map_smul' := fun c f => by
          apply Representation.IntertwiningMap.ext
          ext v
          simp
        left_inv := fun f => by
          apply Representation.IntertwiningMap.ext
          ext v
          simp
        right_inv := fun g => by
          apply Representation.IntertwiningMap.ext
          ext v
          simp }
    rw [Φ.finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]
  · have : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
    exact Module.finrank_zero_of_subsingleton

/-! ### Weil-group invariants -/

section WeilGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- A vector fixed by inertia and by geometric Frobenius is fixed by the whole Weil
group. -/
theorem fixed_of_inertia_of_frobenius {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Weil.Local.localWeilGroup F) V) {v : V}
    (hI : ∀ i ∈ Weil.Local.localInertia F, ρ i v = v)
    (hΦ : ρ (Weil.Local.localGeometricFrobenius F) v = v)
    (g : Weil.Local.localWeilGroup F) : ρ g v = v := by
  set Φ := Weil.Local.localGeometricFrobenius F
  have hinv : ρ Φ⁻¹ v = v := by
    conv_lhs => rw [← hΦ]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hpow : ∀ n : ℤ, ρ (Φ ^ n) v = v := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, hΦ, ih]
    | pred n ih => rw [zpow_sub_one, map_mul, Module.End.mul_apply, hinv, ih]
  let d := Weil.Local.localDegreeInt F g
  have hd : Weil.Local.localDegree F (Φ ^ d) = Weil.Local.localDegree F g := by
    rw [map_zpow, Weil.Local.localGeometricFrobenius_degree]
    apply Multiplicative.toAdd.injective
    simp [d, Weil.Local.localDegreeInt]
  have hi : g / Φ ^ d ∈ Weil.Local.localInertia F := by
    change Weil.Local.localDegree F (g / Φ ^ d) = 1
    rw [_root_.map_div, hd, div_self']
  calc ρ g v = ρ (g / Φ ^ d) (ρ (Φ ^ d) v) := by
        rw [← Module.End.mul_apply, ← map_mul, div_mul_cancel]
    _ = v := by rw [hpow, hI _ hi]

/-- The pair of two zero-monodromy Weil representations. -/
abbrev zeroMonodromyPair (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F) :
    WeilDeligneRepresentation.{0, uF, uV} ℂ (Weil.Local.localWeilGroup F)
      (Weil.Local.localNormCharacter F).toMonoidHom :=
  WeilDeligneRepresentation.tensor
    (WeilDeligneRepresentation.zeroMonodromy (Weil.Local.localNormCharacter F).toMonoidHom A)
    (WeilDeligneRepresentation.zeroMonodromy (Weil.Local.localNormCharacter F).toMonoidHom B)

theorem zeroMonodromyPair_monodromy (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F) :
    (zeroMonodromyPair F A B).monodromy = 0 := by
  have hz : (TensorProduct.map (0 : Module.End ℂ A) (1 : Module.End ℂ B) +
      TensorProduct.map (1 : Module.End ℂ A) (0 : Module.End ℂ B) :
        Module.End ℂ (TensorProduct ℂ A B)) = 0 := by
    rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  exact hz

/-- A Weil-invariant vector of the tensor product, as an element of the inertia-fixed
monodromy kernel of the zero-monodromy pair. -/
def toInertiaKernel (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F)
    (y : (FiniteRepresentation.tensor A B).representation.invariants) :
    (zeroMonodromyPair F A B).inertiaKernelRepresentation (Weil.Local.localInertia F) :=
  ⟨⟨y.val, by
    change (zeroMonodromyPair F A B).monodromy y.val = 0
    rw [zeroMonodromyPair_monodromy]
    rfl⟩, fun i => Subtype.ext (y.property i)⟩

theorem toInertiaKernel_mem_eigenspace (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F)
    (y : (FiniteRepresentation.tensor A B).representation.invariants) :
    toInertiaKernel F A B y ∈ (LocalFactor.WeilDeligne.kernelOperator (zeroMonodromyPair F A B)
        (Weil.Local.localInertia F) (Weil.Local.localGeometricFrobenius F)).eigenspace 1 := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [one_smul]
  exact Subtype.ext (Subtype.ext (y.property _))

/-- The Frobenius-fixed vectors of the inertia invariants of a zero-monodromy pair are
exactly the Weil-group invariants of the tensor product. -/
def eigenspaceKernelOperatorEquiv (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F) :
    (LocalFactor.WeilDeligne.kernelOperator (zeroMonodromyPair F A B)
        (Weil.Local.localInertia F) (Weil.Local.localGeometricFrobenius F)).eigenspace 1 ≃ₗ[ℂ]
      (FiniteRepresentation.tensor A B).representation.invariants where
  toFun x := ⟨x.val.val.val, fun g => by
    apply fixed_of_inertia_of_frobenius F (FiniteRepresentation.tensor A B).representation
    · intro i hi
      exact congrArg Subtype.val (x.val.property ⟨i, hi⟩)
    · have hx := (Module.End.mem_eigenspace_iff.mp x.property)
      rw [one_smul] at hx
      exact congrArg (fun y => y.val.val) hx⟩
  invFun y := ⟨toInertiaKernel F A B y, toInertiaKernel_mem_eigenspace F A B y⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl

/-- An equivalence of representations identifies their invariants. -/
def invariantsEquivOfEquiv {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) : ρ.invariants ≃ₗ[ℂ] σ.invariants where
  toFun x := ⟨e x.val, fun g => by
    have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x.val
    rw [x.property g, Representation.Equiv.coe_toIntertwiningMap] at h
    exact h.symm⟩
  invFun y := ⟨e.symm y.val, fun g => by
    have h := Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g y.val
    rw [y.property g, Representation.Equiv.coe_toIntertwiningMap] at h
    exact h.symm⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

open scoped Classical in
/-- The pole order at `s = 0` of the arithmetic pair L-factor of two irreducible unitary
Weil representations with zero monodromy: the multiplicity of the root `1` of
`det(1 - Φ X | (A ⊗ B)^I)` is `1` if `B` is equivalent to the dual of `A`, and `0`
otherwise. -/
theorem rootMultiplicity_one_eulerPolynomial_zeroMonodromyPair
    (A B : Weil.Local.LocalWeilRepresentation.{uF, uV} F)
    (hA : A.IsIrreducible) (hB : B.IsIrreducible) (hAu : A.IsUnitary) (hBu : B.IsUnitary) :
    (LocalFactor.WeilDeligne.eulerPolynomial (zeroMonodromyPair F A B)
        (Weil.Local.localInertia F) (Weil.Local.localGeometricFrobenius F)).rootMultiplicity 1 =
      if Nonempty ((FiniteRepresentation.dual A).representation.Equiv B.representation)
      then 1 else 0 := by
  obtain ⟨h, hh⟩ := (zeroMonodromyPair F A B).isUnitary_inertiaKernelRepresentation
    (Weil.Local.localInertia F) (WeilDeligneRepresentation.tensor_isUnitary hAu hBu)
  unfold LocalFactor.WeilDeligne.eulerPolynomial
  rw [rootMultiplicity_one_eulerPolynomial_of_preserves_positive_form _ h
    (hh (Weil.Local.localGeometricFrobenius F)), (eigenspaceKernelOperatorEquiv F A B).finrank_eq]
  let A' := FiniteRepresentation.dual A
  let e : FiniteRepresentation.Equiv (FiniteRepresentation.tensor A B)
      (FiniteRepresentation.of (Representation.linHom A'.representation B.representation)) :=
    (FiniteRepresentation.tensorEquiv (FiniteRepresentation.dualDualEquiv A)
      (Representation.Equiv.refl B.representation)).trans
        (Representation.Equiv.dualTensorHom A'.representation B.representation)
  rw [(invariantsEquivOfEquiv e).finrank_eq,
    (Representation.invariantsEquivIntertwiningMap A'.representation B.representation).finrank_eq]
  have : A'.representation.IsIrreducible := (FiniteRepresentation.isIrreducible_dual_iff A).mpr hA
  have : B.representation.IsIrreducible := hB
  exact finrank_intertwiningMap_eq _ _

end WeilGroup

/-! ### Unitary Weil basis classes -/

section Basis

open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.LocalWeil

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- A basis class is determined by its underlying isomorphism class. -/
theorem weil_underlyingClass_injective {G : Type*} [Group G] [TopologicalSpace G] :
    Function.Injective (Weil.underlyingClass.{_, uV} G) := by
  intro x y h
  obtain ⟨n, ⟨cx, hx⟩⟩ := x
  obtain ⟨m, ⟨cy, hy⟩⟩ := y
  have hc : cx = cy := FiniteRepresentation.forgetPropertyClass_injective _ h
  subst hc
  have hnm : n = m := PNat.coe_injective (hx.symm.trans hy)
  subst hnm
  rfl

theorem eq_unitaryDualBasisEquiv_iff (a b : UnitaryBasis.{uF, uV} F) :
    a = unitaryDualBasisEquiv F b ↔
      Weil.underlyingClass (Weil.Local.localWeilGroup F) a.val =
        FiniteRepresentation.dualClass
          (Weil.underlyingClass (Weil.Local.localWeilGroup F) b.val) := by
  rw [Subtype.ext_iff, unitaryDualBasisEquiv_val]
  constructor
  · intro h
    rw [h, underlyingClass_dualBasisEquiv]
  · intro h
    apply weil_underlyingClass_injective
    rw [h, underlyingClass_dualBasisEquiv]

open scoped Classical in
/-- The pole order at `s = 0` of the arithmetic pair L-factor of two unitary Weil basis
classes: `L(s, a ⊗ b)` has a simple pole at `s = 0` if `a` is the dual of `b`, and no
pole otherwise. -/
theorem orderAtOneInt_arithmeticPairLFactor_unitaryBasisPairClass
    (a b : UnitaryBasis.{uF, uV} F) :
    orderAtOneInt (Correspondence.arithmeticPairLFactor F (unitaryBasisPairClass F a)
        (unitaryBasisPairClass F b)) =
      -(if a = unitaryDualBasisEquiv F b then 1 else 0) := by
  obtain ⟨⟨n, ⟨ca, hca⟩⟩, hua⟩ := a
  obtain ⟨⟨m, ⟨cb, hcb⟩⟩, hub⟩ := b
  induction ca using Quotient.inductionOn with
  | h A =>
    induction cb using Quotient.inductionOn with
    | h B =>
      obtain ⟨Au, hAu, hAcl⟩ := hua
      obtain ⟨Bu, hBu, hBcl⟩ := hub
      have hAu' : A.val.IsUnitary := by
        change FiniteRepresentation.classOf Au = FiniteRepresentation.classOf A.val at hAcl
        obtain ⟨e⟩ := (FiniteRepresentation.classOf_eq_iff _ _).mp hAcl
        exact FiniteRepresentation.isUnitary_of_equiv e.symm hAu
      have hBu' : B.val.IsUnitary := by
        change FiniteRepresentation.classOf Bu = FiniteRepresentation.classOf B.val at hBcl
        obtain ⟨e⟩ := (FiniteRepresentation.classOf_eq_iff _ _).mp hBcl
        exact FiniteRepresentation.isUnitary_of_equiv e.symm hBu
      have hL : Correspondence.arithmeticPairLFactor F
          (unitaryBasisPairClass F ⟨⟨n, ⟨Quotient.mk _ A, hca⟩⟩, ⟨Au, hAu, hAcl⟩⟩)
          (unitaryBasisPairClass F ⟨⟨m, ⟨Quotient.mk _ B, hcb⟩⟩, ⟨Bu, hBu, hBcl⟩⟩) =
          (algebraMap ℂ[X] (RatFunc ℂ) (LocalFactor.WeilDeligne.eulerPolynomial
            (zeroMonodromyPair F A.val B.val) (Weil.Local.localInertia F)
            (Weil.Local.localGeometricFrobenius F)))⁻¹ := rfl
      have hne : LocalFactor.WeilDeligne.eulerPolynomial (zeroMonodromyPair F A.val B.val)
          (Weil.Local.localInertia F) (Weil.Local.localGeometricFrobenius F) ≠ 0 :=
        LocalFactor.eulerPolynomial_ne_zero _
      rw [hL, orderAtOneInt_inv_algebraMap hne,
        rootMultiplicity_one_eulerPolynomial_zeroMonodromyPair F A.val B.val A.property.2
          B.property.2 hAu' hBu']
      rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine congrArg Neg.neg (if_congr ?_ rfl rfl)
      rw [eq_unitaryDualBasisEquiv_iff]
      change _ ↔ FiniteRepresentation.classOf A.val =
          FiniteRepresentation.dualClass (FiniteRepresentation.classOf B.val)
      rw [FiniteRepresentation.dualClass_classOf, FiniteRepresentation.classOf_eq_iff]
      constructor
      · rintro ⟨e⟩
        exact ⟨(FiniteRepresentation.dualDualEquiv A.val).trans
          (FiniteRepresentation.dualEquiv e).symm⟩
      · rintro ⟨e⟩
        exact ⟨((FiniteRepresentation.dualDualEquiv B.val).trans
          (FiniteRepresentation.dualEquiv e)).symm⟩

/-- The order at `X = 1` of the virtual pair L-factor `L(s, x ⊗ y)` of unitary virtual
Weil classes is minus the coefficient pairing of `x` with the dual of `y`. -/
theorem orderAtOneInt_unitaryPairLFactor (x y : UnitaryLattice.{uF, uV} F) :
    orderAtOneInt (unitaryPairLFactor F x y) =
      -unitaryPairing F x (unitaryDualLatticeEquiv F y) := by
  classical
  let L₁ : UnitaryLattice.{uF, uV} F →ₗ[ℤ] UnitaryLattice.{uF, uV} F →ₗ[ℤ] ℤ :=
    ((exactPairLFactorHom F).compl₁₂ (unitaryRealize F) (unitaryRealize F)).compr₂
      orderAtOneHom.toIntLinearMap
  let L₂ : UnitaryLattice.{uF, uV} F →ₗ[ℤ] UnitaryLattice.{uF, uV} F →ₗ[ℤ] ℤ :=
    -((unitaryPairing F).compl₂ (unitaryDualLatticeEquiv F).toLinearMap)
  have hL : L₁ = L₂ := by
    refine integralBasis.ext fun a => integralBasis.ext fun b => ?_
    change orderAtOneHom (exactPairLFactorHom F (unitaryRealize F (generator a))
        (unitaryRealize F (generator b))) =
      -unitaryPairing F (generator a) (unitaryDualLatticeEquiv F (generator b))
    rw [orderAtOneHom_apply, ← arithmeticPairLFactor_unitaryBasisPairClass,
      orderAtOneInt_arithmeticPairLFactor_unitaryBasisPairClass,
      unitaryDualLatticeEquiv_generator]
    change _ = -VirtualRepresentation.pairing (generator a) (generator _)
    rw [pairing_generator_generator]
    split_ifs <;> rfl
  have h := LinearMap.congr_fun₂ hL x y
  change orderAtOneHom (exactPairLFactorHom F (unitaryRealize F x) (unitaryRealize F y)) =
    -unitaryPairing F x (unitaryDualLatticeEquiv F y) at h
  rw [unitaryPairLFactor_eq_exact, ← orderAtOneHom_apply, h]

end Basis

end Langlands.Global.PoleComparison
