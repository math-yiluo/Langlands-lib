import Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting

/-! # Splitting families and splitting functions of a bisector incarnation

For a bisector datum `δ = (D, η)` of a split pinning, `n` with `NeZero n` and a pairing `h` on
`Fˣ/Fˣⁿ`, the passage `χ̃ ↦ χ`, `χ(a, y) = χ̃_a((y, 1))`, from splitting families of the
incarnation of `δ` to splitting functions is a bijection (Gan–Gao, Lemma 6.1, second step).

Write `E` for `E_{Q,n} / s_f(Y^sc_{Q,n})`, `ι` for its inclusion of `Fˣ/Fˣⁿ` and `P(y)` for the
class of `(y, 1)`. Every element of `E` is `ι(z) P(y)`, so a splitting family is determined by
its splitting function. Conversely, a splitting function `χ` makes `(z, y) ↦ h(z, a) χ(a, y)`
compatible with the product formula of the points `ι(z) P(y)`; it is trivial on every pair with
`ι(t) P(w) = 1` because these `w` form `Y^sc_{Q,n}` and the defect `w ↦ h(t_w, a) χ(a, w)` is a
homomorphism on `Y^sc_{Q,n}` trivial on the modified simple coroots by condition (d). Hence
`ι(z) P(y) ↦ h(z, a) χ(a, y)` is a well-defined character, and condition (c) with
`h(a, b) ^ (2 Q(y)) = 1` on `Y_{Q,n}` gives the defect of a splitting family. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology

namespace Langlands.Covering.BrylinskiDeligne

namespace SplittingFunctionBijective

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)
    (n : ℕ) [NeZero n]

/-! ### The points `ι(z) P(y)` -/

/-- The bisector point over `0` is the identity. -/
theorem bisectorLatticePoint_zero : bisectorLatticePoint δ n 0 = 1 := by
  have hP := bisectorLatticePoint_mul δ n 0 0
  rw [add_zero] at hP
  have h0 : δ.bisector.form ((0 : congruenceLattice (polarization Q.form) n) :
      cocharacterLattice p.torus) ((0 : congruenceLattice (polarization Q.form) n) :
      cocharacterLattice p.torus) = 0 := by
    simp
  rw [h0, zpow_zero, map_one, one_mul] at hP
  exact mul_right_cancel (hP.trans (one_mul _).symm)

/-- Every element of `E_{Q,n} / s_f(Y^sc_{Q,n})` is `ι(z) P(y)` for some `z ∈ Fˣ/Fˣⁿ` and
`y ∈ Y_{Q,n}`. -/
theorem exists_inl_mul_bisectorLatticePoint (e : SecondTwistLattice δ.incarnation n) :
    ∃ (z : UnitsModPow F n) (y : congruenceLattice (polarization Q.form) n),
      (secondTwistLatticeExtension δ.incarnation n).inl z * bisectorLatticePoint δ n y = e := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (modifiedCorootLattice Q n)
    ((secondTwistLatticeExtension δ.incarnation n).rightHom e).toAdd
  have hy' : Multiplicative.ofAdd
      (Submodule.Quotient.mk y : congruenceLattice (polarization Q.form) n ⧸
        modifiedCorootLattice Q n) =
      (secondTwistLatticeExtension δ.incarnation n).rightHom e :=
    congrArg Multiplicative.ofAdd hy
  have hker : e * (bisectorLatticePoint δ n y)⁻¹ ∈
      (secondTwistLatticeExtension δ.incarnation n).rightHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, rightHom_bisectorLatticePoint, hy', mul_inv_cancel]
  rw [← (secondTwistLatticeExtension δ.incarnation n).range_inl_eq_ker_rightHom] at hker
  obtain ⟨z, hz⟩ := hker
  exact ⟨z, y, by rw [hz, inv_mul_cancel_right]⟩

/-- The same decomposition, with the pair `(z, y)` as one point of the product. -/
theorem exists_pair_inl_mul_bisectorLatticePoint (e : SecondTwistLattice δ.incarnation n) :
    ∃ zy : UnitsModPow F n × congruenceLattice (polarization Q.form) n,
      (secondTwistLatticeExtension δ.incarnation n).inl zy.1 * bisectorLatticePoint δ n zy.2 =
        e := by
  obtain ⟨z, y, hzy⟩ := exists_inl_mul_bisectorLatticePoint δ n e
  exact ⟨(z, y), hzy⟩

variable {δ n}

/-- The product formula `ι(z) P(y) · ι(z') P(y') = ι(z z' [-1]^{D(y, y')}) P(y + y')`. -/
theorem inl_mul_bisectorLatticePoint_mul (z z' : UnitsModPow F n)
    (y y' : congruenceLattice (polarization Q.form) n) :
    (secondTwistLatticeExtension δ.incarnation n).inl z * bisectorLatticePoint δ n y *
        ((secondTwistLatticeExtension δ.incarnation n).inl z' * bisectorLatticePoint δ n y') =
      (secondTwistLatticeExtension δ.incarnation n).inl (z * z' *
          QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ) ^
            δ.bisector.form (y : cocharacterLattice p.torus) y') *
        bisectorLatticePoint δ n (y + y') := by
  rw [map_mul, map_mul, mul_assoc _ _ (bisectorLatticePoint δ n (y + y')),
    ← bisectorLatticePoint_mul, mul_mul_mul_comm]

/-- The class `z` with `ι(z) P(y) = 1` is unique. -/
theorem eq_of_inl_mul_bisectorLatticePoint_eq_one {t t' : UnitsModPow F n}
    {y : congruenceLattice (polarization Q.form) n}
    (ht : (secondTwistLatticeExtension δ.incarnation n).inl t * bisectorLatticePoint δ n y = 1)
    (ht' : (secondTwistLatticeExtension δ.incarnation n).inl t' * bisectorLatticePoint δ n y = 1) :
    t = t' :=
  (secondTwistLatticeExtension δ.incarnation n).inl_injective
    (mul_right_cancel (ht.trans ht'.symm))

/-- Over a point of `Y^sc_{Q,n}` the bisector point lies in the image of `Fˣ/Fˣⁿ`. -/
theorem exists_inl_mul_bisectorLatticePoint_eq_one
    {y : congruenceLattice (polarization Q.form) n} (hy : y ∈ modifiedCorootLattice Q n) :
    ∃ t : UnitsModPow F n,
      (secondTwistLatticeExtension δ.incarnation n).inl t * bisectorLatticePoint δ n y = 1 := by
  have hker : bisectorLatticePoint δ n y ∈
      (secondTwistLatticeExtension δ.incarnation n).rightHom.ker := by
    rw [MonoidHom.mem_ker, rightHom_bisectorLatticePoint,
      (Submodule.Quotient.mk_eq_zero _).mpr hy]
    rfl
  rw [← (secondTwistLatticeExtension δ.incarnation n).range_inl_eq_ker_rightHom] at hker
  obtain ⟨s, hs⟩ := hker
  exact ⟨s⁻¹, by rw [map_inv, hs, inv_mul_cancel]⟩

/-- If `ι(t) P(y) = 1`, then `y` lies in `Y^sc_{Q,n}`. -/
theorem mem_modifiedCorootLattice_of_inl_mul_bisectorLatticePoint_eq_one {t : UnitsModPow F n}
    {y : congruenceLattice (polarization Q.form) n}
    (ht : (secondTwistLatticeExtension δ.incarnation n).inl t * bisectorLatticePoint δ n y = 1) :
    y ∈ modifiedCorootLattice Q n := by
  have hr := congrArg (secondTwistLatticeExtension δ.incarnation n).rightHom ht
  rw [map_mul, GroupExtension.rightHom_inl, one_mul, rightHom_bisectorLatticePoint,
    map_one] at hr
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Multiplicative.toAdd hr)

/-! ### The values `h(z, a) χ(a, y)` of a splitting function -/

variable {h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ}

/-- A splitting function vanishes at `y = 0`: `χ(a, 0) = 1`. -/
theorem splittingFunction_apply_zero (ψ : SplittingFunction δ n h) (a : UnitsModPow F n) :
    ψ.toFun a 0 = 1 := by
  have hb := ψ.map_add' a 0 0
  rw [add_zero] at hb
  have h0 : δ.bisector.form ((0 : congruenceLattice (polarization Q.form) n) :
      cocharacterLattice p.torus) ((0 : congruenceLattice (polarization Q.form) n) :
      cocharacterLattice p.torus) = 0 := by
    simp
  rw [h0, zpow_zero, mul_one] at hb
  exact mul_left_cancel (hb.trans (mul_one _).symm)

variable (ψ : SplittingFunction δ n h) (a : UnitsModPow F n)

/-- The values `h(z, a) χ(a, y)` obey the product formula of the points `ι(z) P(y)`, by
condition (b). -/
theorem pairing_mul_splittingFunction_mul (z z' : UnitsModPow F n)
    (y y' : congruenceLattice (polarization Q.form) n) :
    h z a * ψ.toFun a y * (h z' a * ψ.toFun a y') =
      h (z * z' * QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ) ^
          δ.bisector.form (y : cocharacterLattice p.torus) y') a *
        ψ.toFun a (y + y') := by
  rw [map_mul, map_mul, map_zpow, MonoidHom.mul_apply, MonoidHom.mul_apply,
    MonoidHom.zpow_apply, mul_assoc _ _ (ψ.toFun a (y + y')),
    mul_comm (h (QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ)) a ^
      δ.bisector.form (y : cocharacterLattice p.torus) y') (ψ.toFun a (y + y')),
    ← ψ.map_add' a y y', mul_mul_mul_comm]

/-- If `ι(t₁) P(y₁)`, `ι(t₂) P(y₂)` and `ι(t₃) P(y₁ + y₂)` are trivial, the corresponding values
multiply. -/
theorem pairing_mul_splittingFunction_add {t₁ t₂ t₃ : UnitsModPow F n}
    {y₁ y₂ : congruenceLattice (polarization Q.form) n}
    (h₁ : (secondTwistLatticeExtension δ.incarnation n).inl t₁ * bisectorLatticePoint δ n y₁ = 1)
    (h₂ : (secondTwistLatticeExtension δ.incarnation n).inl t₂ * bisectorLatticePoint δ n y₂ = 1)
    (h₃ : (secondTwistLatticeExtension δ.incarnation n).inl t₃ *
      bisectorLatticePoint δ n (y₁ + y₂) = 1) :
    h t₃ a * ψ.toFun a (y₁ + y₂) = h t₁ a * ψ.toFun a y₁ * (h t₂ a * ψ.toFun a y₂) := by
  have h₄ : (secondTwistLatticeExtension δ.incarnation n).inl (t₁ * t₂ *
      QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ) ^
        δ.bisector.form (y₁ : cocharacterLattice p.torus) y₂) *
      bisectorLatticePoint δ n (y₁ + y₂) = 1 := by
    rw [← inl_mul_bisectorLatticePoint_mul, h₁, h₂, one_mul]
  rw [eq_of_inl_mul_bisectorLatticePoint_eq_one h₃ h₄]
  exact (pairing_mul_splittingFunction_mul ψ a t₁ t₂ y₁ y₂).symm

/-- The class `t_w ∈ Fˣ/Fˣⁿ` with `ι(t_w) P(w) = 1`, for `w ∈ Y^sc_{Q,n}`. -/
private def corootClass (w : modifiedCorootLattice Q n) : UnitsModPow F n :=
  Classical.choose (exists_inl_mul_bisectorLatticePoint_eq_one (δ := δ) w.property)

private theorem corootClass_spec (w : modifiedCorootLattice Q n) :
    (secondTwistLatticeExtension δ.incarnation n).inl (corootClass (δ := δ) w) *
      bisectorLatticePoint δ n w = 1 :=
  Classical.choose_spec (exists_inl_mul_bisectorLatticePoint_eq_one (δ := δ) w.property)

/-- The defect `w ↦ h(t_w, a) χ(a, w)` on `Y^sc_{Q,n}`, a homomorphism by condition (b). -/
private def corootDefect : Multiplicative (modifiedCorootLattice Q n) →* ℂˣ :=
  MonoidHom.mk' (fun w => h (corootClass (δ := δ) w.toAdd) a *
      ψ.toFun a (w.toAdd : congruenceLattice (polarization Q.form) n))
    fun w₁ w₂ => pairing_mul_splittingFunction_add ψ a (corootClass_spec w₁.toAdd)
      (corootClass_spec w₂.toAdd) (corootClass_spec (w₁ * w₂).toAdd)

/-- The defect is trivial: it is trivial on the modified simple coroots by condition (d), and
these form a basis of `Y^sc_{Q,n}`. -/
private theorem corootDefect_eq_one : corootDefect ψ a = 1 := by
  apply multiplicative_hom_ext_basis (modifiedSimpleCorootBasis Q n)
  intro i
  rw [MonoidHom.one_apply]
  change h (corootClass (δ := δ) (modifiedSimpleCorootBasis Q n i)) a *
    ψ.toFun a (modifiedSimpleCorootBasis Q n i : congruenceLattice (polarization Q.form) n) = 1
  have hα := inl_mul_bisectorLatticePoint_modifiedSimpleCoroot δ n i
  have hspec := corootClass_spec (δ := δ) (modifiedSimpleCorootBasis Q n i)
  rw [coe_modifiedSimpleCorootBasis] at hspec ⊢
  rw [eq_of_inl_mul_bisectorLatticePoint_eq_one hspec hα, ψ.map_modifiedSimpleCoroot' a i,
    mul_inv_cancel]

/-- Compatibility with the kernel: if `ι(t) P(y) = 1`, then `h(t, a) χ(a, y) = 1`. -/
theorem pairing_mul_splittingFunction_eq_one {t : UnitsModPow F n}
    {y : congruenceLattice (polarization Q.form) n}
    (ht : (secondTwistLatticeExtension δ.incarnation n).inl t * bisectorLatticePoint δ n y = 1) :
    h t a * ψ.toFun a y = 1 := by
  have hy := mem_modifiedCorootLattice_of_inl_mul_bisectorLatticePoint_eq_one ht
  have hg := DFunLike.congr_fun (corootDefect_eq_one ψ a) (Multiplicative.ofAdd ⟨y, hy⟩)
  rw [MonoidHom.one_apply] at hg
  rw [eq_of_inl_mul_bisectorLatticePoint_eq_one ht (corootClass_spec ⟨y, hy⟩)]
  exact hg

/-- Well-definedness: equal points `ι(z) P(y) = ι(z') P(y')` give equal values
`h(z, a) χ(a, y) = h(z', a) χ(a, y')`. -/
theorem pairing_mul_splittingFunction_congr {z z' : UnitsModPow F n}
    {y y' : congruenceLattice (polarization Q.form) n}
    (he : (secondTwistLatticeExtension δ.incarnation n).inl z * bisectorLatticePoint δ n y =
      (secondTwistLatticeExtension δ.incarnation n).inl z' * bisectorLatticePoint δ n y') :
    h z a * ψ.toFun a y = h z' a * ψ.toFun a y' := by
  obtain ⟨z'', y'', hinv⟩ := exists_inl_mul_bisectorLatticePoint δ n
    ((secondTwistLatticeExtension δ.incarnation n).inl z' * bisectorLatticePoint δ n y')⁻¹
  have h₁ : h z a * ψ.toFun a y * (h z'' a * ψ.toFun a y'') = 1 := by
    rw [pairing_mul_splittingFunction_mul]
    apply pairing_mul_splittingFunction_eq_one ψ a
    rw [← inl_mul_bisectorLatticePoint_mul, hinv, he, mul_inv_cancel]
  have h₂ : h z' a * ψ.toFun a y' * (h z'' a * ψ.toFun a y'') = 1 := by
    rw [pairing_mul_splittingFunction_mul]
    apply pairing_mul_splittingFunction_eq_one ψ a
    rw [← inl_mul_bisectorLatticePoint_mul, hinv, mul_inv_cancel]
  exact mul_right_cancel (h₁.trans h₂.symm)

/-! ### The splitting family of a splitting function -/

/-- A chosen decomposition `e = ι(z) P(y)`. -/
private def decomposition (e : SecondTwistLattice δ.incarnation n) :
    UnitsModPow F n × congruenceLattice (polarization Q.form) n :=
  Classical.choose (exists_pair_inl_mul_bisectorLatticePoint δ n e)

private theorem decomposition_spec (e : SecondTwistLattice δ.incarnation n) :
    (secondTwistLatticeExtension δ.incarnation n).inl (decomposition e).1 *
      bisectorLatticePoint δ n (decomposition e).2 = e :=
  Classical.choose_spec (exists_pair_inl_mul_bisectorLatticePoint δ n e)

/-- The function `ι(z) P(y) ↦ h(z, a) χ(a, y)` on `E_{Q,n} / s_f(Y^sc_{Q,n})`. -/
private def familyFun (e : SecondTwistLattice δ.incarnation n) : ℂˣ :=
  h (decomposition e).1 a * ψ.toFun a (decomposition e).2

private theorem familyFun_inl_mul (z : UnitsModPow F n)
    (y : congruenceLattice (polarization Q.form) n) :
    familyFun ψ a ((secondTwistLatticeExtension δ.incarnation n).inl z *
      bisectorLatticePoint δ n y) = h z a * ψ.toFun a y :=
  pairing_mul_splittingFunction_congr ψ a (decomposition_spec _)

/-- The character `χ̃_a : ι(z) P(y) ↦ h(z, a) χ(a, y)` of `E_{Q,n} / s_f(Y^sc_{Q,n})`. -/
def familyCharacter : Dual.Character (SecondTwistLattice δ.incarnation n) where
  toFun := familyFun ψ a
  map_one' := by
    have h1 : (secondTwistLatticeExtension δ.incarnation n).inl 1 *
        bisectorLatticePoint δ n 0 = 1 := by
      rw [map_one, one_mul, bisectorLatticePoint_zero]
    rw [← h1, familyFun_inl_mul, map_one h, MonoidHom.one_apply, one_mul,
      splittingFunction_apply_zero]
  map_mul' e e' := by
    obtain ⟨z, y, rfl⟩ := exists_inl_mul_bisectorLatticePoint δ n e
    obtain ⟨z', y', rfl⟩ := exists_inl_mul_bisectorLatticePoint δ n e'
    rw [inl_mul_bisectorLatticePoint_mul, familyFun_inl_mul, familyFun_inl_mul,
      familyFun_inl_mul, pairing_mul_splittingFunction_mul]

theorem familyCharacter_inl_mul (z : UnitsModPow F n)
    (y : congruenceLattice (polarization Q.form) n) :
    familyCharacter ψ a ((secondTwistLatticeExtension δ.incarnation n).inl z *
      bisectorLatticePoint δ n y) = h z a * ψ.toFun a y :=
  familyFun_inl_mul ψ a z y

/-- The splitting family `a ↦ χ̃_a` of a splitting function. -/
def ofSplittingFunction : SplittingCharacterFamily δ.incarnation n h where
  toFun := familyCharacter ψ
  map_inl' a b := by
    change familyCharacter ψ a ((secondTwistLatticeExtension δ.incarnation n).inl b) = h b a
    have hb := familyCharacter_inl_mul ψ a b 0
    rw [bisectorLatticePoint_zero, mul_one, splittingFunction_apply_zero, mul_one] at hb
    exact hb
  map_mul' a a' := by
    refine MonoidHom.ext fun e => ?_
    obtain ⟨z, y, rfl⟩ := exists_inl_mul_bisectorLatticePoint δ n e
    have hc : (firstTwistData Q n h).c₁ a a' ((secondTwistLatticeExtension δ.incarnation n).rightHom
        ((secondTwistLatticeExtension δ.incarnation n).inl z * bisectorLatticePoint δ n y)) =
        h a a' ^ Q.form (y : cocharacterLattice p.torus) := by
      rw [map_mul, GroupExtension.rightHom_inl, one_mul, rightHom_bisectorLatticePoint]
      rfl
    show familyCharacter ψ (a * a') ((secondTwistLatticeExtension δ.incarnation n).inl z *
        bisectorLatticePoint δ n y) =
      (firstTwistData Q n h).c₁ a a' ((secondTwistLatticeExtension δ.incarnation n).rightHom
        ((secondTwistLatticeExtension δ.incarnation n).inl z * bisectorLatticePoint δ n y)) *
        (familyCharacter ψ a ((secondTwistLatticeExtension δ.incarnation n).inl z *
            bisectorLatticePoint δ n y) *
          familyCharacter ψ a' ((secondTwistLatticeExtension δ.incarnation n).inl z *
            bisectorLatticePoint δ n y))
    rw [hc, familyCharacter_inl_mul, familyCharacter_inl_mul, familyCharacter_inl_mul,
      map_mul (h z)]
    have hψ := ψ.map_mul' a a' y
    have hX := pairing_zpow_mul_self (n := n) (h := h) a a' y
    generalize h a a' ^ Q.form (y : cocharacterLattice p.torus) = X at hψ hX ⊢
    calc h z a * h z a' * ψ.toFun (a * a') y
        = h z a * h z a' * ψ.toFun (a * a') y * (X * X) := by rw [hX, mul_one]
      _ = X * (h z a * h z a' * (ψ.toFun (a * a') y * X)) := by ac_rfl
      _ = X * (h z a * ψ.toFun a y * (h z a' * ψ.toFun a' y)) := by
        rw [← hψ, mul_mul_mul_comm]

/-- The splitting function of `ofSplittingFunction ψ` is `ψ`. -/
theorem toSplittingFunction_ofSplittingFunction :
    (ofSplittingFunction ψ).toSplittingFunction = ψ := by
  refine SplittingFunction.ext (funext fun a => funext fun y => ?_)
  change familyCharacter ψ a (bisectorLatticePoint δ n y) = ψ.toFun a y
  have hy := familyCharacter_inl_mul ψ a 1 y
  rw [map_one (secondTwistLatticeExtension δ.incarnation n).inl, one_mul, map_one h,
    MonoidHom.one_apply, one_mul] at hy
  exact hy

/-! ### Bijectivity -/

/-- A splitting family is determined by its splitting function. -/
theorem toSplittingFunction_injective :
    Function.Injective
      (SplittingCharacterFamily.toSplittingFunction (δ := δ) (n := n) (h := h)) := by
  intro χ χ' hχ
  refine Dual.FirstTwistData.SplittingFamily.ext (funext fun a => MonoidHom.ext fun e => ?_)
  obtain ⟨z, y, rfl⟩ := exists_inl_mul_bisectorLatticePoint δ n e
  have hy : χ.toFun a (bisectorLatticePoint δ n y) = χ'.toFun a (bisectorLatticePoint δ n y) :=
    congrArg (fun ψ : SplittingFunction δ n h => ψ.toFun a y) hχ
  rw [map_mul, map_mul, χ.map_inl, χ'.map_inl, hy]

/-- Every splitting function comes from a splitting family. -/
theorem toSplittingFunction_surjective :
    Function.Surjective
      (SplittingCharacterFamily.toSplittingFunction (δ := δ) (n := n) (h := h)) :=
  fun ψ => ⟨ofSplittingFunction ψ, toSplittingFunction_ofSplittingFunction ψ⟩

end SplittingFunctionBijective

/-- Splitting families of the incarnation of a bisector datum correspond bijectively to splitting
functions (Gan–Gao, Lemma 6.1, second step). -/
theorem splittingFunctionBijective : SplittingFunctionBijectiveStatement.{u} := by
  intro F _ G _ p Q δ n _ h
  exact ⟨SplittingFunctionBijective.toSplittingFunction_injective,
    SplittingFunctionBijective.toSplittingFunction_surjective⟩

end Langlands.Covering.BrylinskiDeligne
