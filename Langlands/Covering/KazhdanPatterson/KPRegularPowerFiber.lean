import Langlands.Covering.KazhdanPatterson.KPRegularPowerDescent
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

/-! # Conjugacy classes above regular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open JacquetLanglands BaseChange
open scoped Classical
open private charpolyRootEvaluation_unit from Langlands.BaseChange.RegularNormCentralizerAlgebra

variable {F : Type*} [Field F] {r n : ℕ}

/-- Over a fixed regular matrix, taking the conjugacy class of a root is a bijection
onto the classes whose powers are conjugate to that matrix. -/
def regularRootClassEquiv (n : ℕ) (g : GeneralLinear r F) (hg : IsRegularSemisimple g) :
    {y : GeneralLinear r F // y ^ n = g} ≃ powerClassFiber n g := by
  let f : {y : GeneralLinear r F // y ^ n = g} → powerClassFiber n g :=
    fun y => ⟨ConjClasses.mk y.val, y.val, rfl, by rw [y.property]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨y,hy⟩ ⟨z,hz⟩ he
    have he' : ConjClasses.mk y = ConjClasses.mk z := congrArg Subtype.val he
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he')
    have hup := congrArg (fun t => t ^ n) hu
    rw [conj_pow, hz, ← hy] at hup
    have hm : u ∈ glCentralizer (y ^ n) := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact mul_inv_eq_iff_eq_mul.mp hup
    rw [glCentralizer_pow_of_regular (hy.symm ▸ hg : IsRegularSemisimple (y ^ n)),
      glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hm
    rw [hm, mul_inv_cancel_right] at hu
    exact Subtype.ext hu
  · rintro ⟨c,y,rfl,hy⟩
    obtain ⟨u, hu⟩ := isConj_iff.mp hy
    refine ⟨⟨u * y * u⁻¹, by rw [conj_pow, hu]⟩, Subtype.ext ?_⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, rfl⟩)).symm

/-- Each root differs from the chosen one by a unique root of unity of the
characteristic polynomial algebra of the regular power. -/
def regularPowerClassEquiv (x : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n)) :
    rootsOfUnity n (AdjoinRoot (x ^ n).val.charpoly) ≃ powerClassFiber n (x ^ n) := by
  let A := AdjoinRoot (x ^ n).val.charpoly
  let f : Aˣ →* GeneralLinear r F := Units.map (charpolyRootEvaluation (x ^ n).val).toMonoidHom
  let v := (regularCyclicBasis F r (x ^ n).val hx).choose
  have hv := (regularCyclicBasis F r (x ^ n).val hx).choose_spec
  have hf : Function.Injective f := fun _ _ h =>
    Units.ext (charpolyRootEvaluation_injective _ v hv (congrArg Units.val h))
  let a := (charpolyRootEvaluation_unit (x ^ n) x v hv (Commute.self_pow x n)).choose
  have ha := (charpolyRootEvaluation_unit (x ^ n) x v hv (Commute.self_pow x n)).choose_spec
  change f a = x at ha
  let e : rootsOfUnity n A → {y : GeneralLinear r F // y ^ n = x ^ n} := fun z =>
    ⟨f (z.val * a), by rw [← map_pow, mul_pow, (mem_rootsOfUnity ..).mp z.property,
      one_mul, map_pow, ha]⟩
  refine (Equiv.ofBijective e ⟨?_, ?_⟩).trans (regularRootClassEquiv n _ hx)
  · intro z w h
    exact Subtype.ext (mul_right_cancel (hf (congrArg Subtype.val h)))
  · rintro ⟨y,hy⟩
    obtain ⟨b,hb⟩ := charpolyRootEvaluation_unit (x ^ n) y v hv
      (by rw [← hy]; exact Commute.self_pow y n)
    change f b = y at hb
    have he : b ^ n = a ^ n := hf (by rw [map_pow, map_pow, ha, hb, hy])
    refine ⟨⟨b / a, (mem_rootsOfUnity ..).mpr (by rw [div_pow, he, div_self'])⟩, Subtype.ext ?_⟩
    change f (b / a * a) = y
    rw [div_mul_cancel, hb]

private def piRoots {I : Type*} (E : I → Type*) [∀ i, Field (E i)] (n : ℕ) :
    rootsOfUnity n (∀ i, E i) ≃ (∀ i, rootsOfUnity n (E i)) where
  toFun a i := restrictRootsOfUnity (Pi.evalRingHom E i) n a
  invFun b := by
    let u : (∀ i, E i)ˣ := ⟨fun i => (b i).val.val, fun i => ↑(b i).val⁻¹,
      funext fun i => (b i).val.val_inv, funext fun i => (b i).val.inv_val⟩
    refine ⟨u, (mem_rootsOfUnity ..).mpr (Units.ext ?_)⟩
    rw [Units.val_pow_eq_pow_val]
    apply funext
    intro i
    rw [Pi.pow_apply]
    exact (Units.val_pow_eq_pow_val (b i).val n).symm.trans
      (congrArg Units.val ((mem_rootsOfUnity ..).mp (b i).property))
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := funext fun _ => Subtype.ext (Units.ext rfl)

/-- For any field decomposition of the characteristic polynomial algebra,
there is one independent choice among `n` roots per factor. -/
theorem card_regularPowerClassFiber [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (x : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n))
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (d : AdjoinRoot (x ^ n).val.charpoly ≃ₐ[F] (∀ i, E i)) :
    Nat.card (powerClassFiber n (x ^ n)) = n ^ Fintype.card I := by
  obtain ⟨ζ,hζ⟩ := hζ
  have hc (i : I) : Nat.card (rootsOfUnity n (E i)) = n :=
    ((isPrimitiveRoot_of_mem_primitiveRoots hζ).map_of_injective
      (algebraMap F (E i)).injective).card_rootsOfUnity
  rw [← Nat.card_congr (regularPowerClassEquiv x hx),
    Nat.card_congr (d.toRingEquiv.toMulEquiv.restrictRootsOfUnity n).toEquiv,
    Nat.card_congr (piRoots E n), Nat.card_pi]
  simp only [hc, Finset.prod_const, Finset.card_univ]

/-- Sum equal class terms over all roots of a regular power. -/
theorem tsum_regularPowerClassFiber [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (x : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n))
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (d : AdjoinRoot (x ^ n).val.charpoly ≃ₐ[F] (∀ i, E i))
    (f : ConjClasses (GeneralLinear r F) → ℂ) (b : ℂ)
    (hb : ∀ y : GeneralLinear r F, y ^ n = x ^ n → f (ConjClasses.mk y) = b) :
    ∑' D : powerClassFiber n (x ^ n), f D.val = (n : ℂ) ^ Fintype.card I * b := by
  have hc := card_regularPowerClassFiber hζ x hx d
  let : Finite (powerClassFiber n (x ^ n)) := Nat.finite_of_card_ne_zero
    (by rw [hc]; exact pow_ne_zero _ (NeZero.ne n))
  let := Fintype.ofFinite (powerClassFiber n (x ^ n))
  have he (D : powerClassFiber n (x ^ n)) : f D.val = b := by
    obtain ⟨y, rfl⟩ := (regularRootClassEquiv n _ hx).surjective D
    exact hb y.val y.property
  rw [tsum_congr he, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hc, nsmul_eq_mul, Nat.cast_pow]

/-- Taking powers on rational conjugacy classes. -/
def kpClassPower (n : ℕ) : ConjClasses (GeneralLinear r F) → ConjClasses (GeneralLinear r F) :=
  Quotient.lift (fun x => ConjClasses.mk (x ^ n)) fun x y h =>
    ConjClasses.mk_eq_mk_iff_isConj.mpr ((show IsConj x y from h).pow n)

private theorem classFiber_eq (n : ℕ) (g : GeneralLinear r F) :
    kpClassPower n ⁻¹' {ConjClasses.mk g} =
      {c | ∃ y : GeneralLinear r F, ConjClasses.mk y = c ∧ IsConj (y ^ n) g} := by
  ext c
  refine Quotient.inductionOn c ?_
  intro x
  change ConjClasses.mk (x ^ n) = ConjClasses.mk g ↔
    ∃ y, ConjClasses.mk y = ConjClasses.mk x ∧ IsConj (y ^ n) g
  refine ⟨fun h => ⟨x,rfl,ConjClasses.mk_eq_mk_iff_isConj.mp h⟩, ?_⟩
  rintro ⟨y,hy,hg⟩
  exact (congrArg (kpClassPower n) hy).symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr hg)

/-- Regroup a convergent class sum by the power class. -/
theorem hasSum_of_powerClassFiber (n : ℕ) (f g : ConjClasses (GeneralLinear r F) → ℂ)
    {z : ℂ} (hf : HasSum f z)
    (hm : ∀ y : GeneralLinear r F, ∑' D : powerClassFiber n y, f D.val = g (ConjClasses.mk y)) :
    HasSum g z := by
  apply (hf.tsum_fiberwise (kpClassPower n)).congr_fun
  intro c
  refine Quotient.inductionOn c ?_
  intro y
  symm
  change ∑' D : kpClassPower n ⁻¹' {ConjClasses.mk y}, f D.val = g (ConjClasses.mk y)
  rw [classFiber_eq]
  exact hm y

attribute [local instance] trivialCoefficientAction

/-- Comparison of regular class sums from the good support condition and a
per-root identity including the multiplicity of roots. -/
theorem KPTraceCoverData.hasSum_regular_of_power {K : Type} [Field K] [NumberField K]
    [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
    (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (f g : ConjClasses (GeneralLinear r K) → ℂ) {z : ℂ} (hf : HasSum f z)
    (hs : ∀ x : GeneralLinear r K, f (ConjClasses.mk x) ≠ 0 → IsRegularSemisimple (x ^ n))
    (ht : ∀ y : GeneralLinear r K, g (ConjClasses.mk y) ≠ 0 → IsRegularSemisimple y ∧
      IsGoodCoverElement (kpNumberFieldAdelicProjection C.datum) (C.rationalLift y))
    (hm : ∀ x : GeneralLinear r K, IsRegularSemisimple (x ^ n) →
      ∀ (I : Type) [Fintype I] (E : I → Type) [∀ i, Field (E i)] [∀ i, Algebra K (E i)],
      (AdjoinRoot (x ^ n).val.charpoly ≃ₐ[K] (∀ i, E i)) →
      (n : ℂ) ^ Fintype.card I * f (ConjClasses.mk x) = g (ConjClasses.mk (x ^ n))) :
    HasSum g z := by
  apply hasSum_of_powerClassFiber n f g hf
  intro y
  by_cases hy : y ∈ kpRegularPowers K n r
  · obtain ⟨hreg, x, rfl⟩ := hy
    have he := (regularMatrixCentralizerAlgebra K r (x ^ n).val hreg).1
    obtain ⟨I, _, E, _, _, d, _⟩ :=
      (Algebra.Etale.iff_exists_algEquiv_prod K (AdjoinRoot (x ^ n).val.charpoly)).mp he
    let := Fintype.ofFinite I
    refine (tsum_regularPowerClassFiber hζ x hreg d f (f (ConjClasses.mk x)) ?_).trans
      (hm x hreg I E d)
    intro u hu
    apply mul_left_cancel₀ (show (n : ℂ) ^ Fintype.card I ≠ 0 from
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    have hn := hm u (hu.symm ▸ hreg) I E
    rw [hu] at hn
    exact (hn d).trans (hm x hreg I E d).symm
  · have hzero : g (ConjClasses.mk y) = 0 := by
      by_contra h
      exact hy ((C.mem_kpRegularPowers_iff_good hr h1 y).mpr (ht y h))
    rw [hzero]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro ⟨D, x, rfl, hx⟩
    by_contra hn
    obtain ⟨u, hu⟩ := isConj_iff.mp hx
    apply hy
    exact ⟨by rw [← hu]; simpa only [inv_inv] using isRegularSemisimple_conj (hs x hn) u⁻¹, u * x * u⁻¹, by rw [conj_pow, hu]⟩

end Langlands.KazhdanPatterson
