import Langlands.Representation.Archimedean.ComplexUnitaryHermitianDual
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters

/-!
# Conjugation of the complex Rankin–Selberg factors of unitarizable pairs

The complex half `UnitaryPairFactorConjugationFor ℂ complexParameterSystem` of
`UnitaryPairFactorConjugationStatement`. The Langlands parameter `ds` of an irreducible
unitarizable `(𝔤, K)`-module of `GL_n(ℂ)` is, up to order, its own Hermitian dual
`ds.map hermitianData`: the invariant positive form turns a standard intertwiner from `ds` into a
nonzero intertwiner from the standard module of `ds` to that of `ds.map hermitianData`, and the
opposite-order statement `complexStandardOppositeOrderHom` then gives the permutation. The pair
factors follow block by block. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix MonoidAlgebra TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.ComplexUnitary

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean ComplexDuality ComplexStandardHomTransposeProof

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem hermitian_conjugate_mul' (ds : List ComplexCharacterData) (i : ℕ) (z : ℂˣ) :
    complexPositionCharacter (ds.map hermitianData) i z *
      complexPositionCharacter (ds.map conjugateData) i z = 1 := by
  rw [show ds.map hermitianData = (ds.map conjugateData).map complexCharacterDataInv by
    rw [List.map_map]
    rfl]
  exact complexPositionCharacter_map_inv_mul (ds.map conjugateData) i z

/-- An invariant positive form `h` on `V` for which `𝔤` acts skew-symmetrically turns a nonzero
standard intertwiner `A` from the standard module of `ds` to `V` into a nonzero intertwiner `T`
from the standard module of `ds` to that of `ds.map hermitianData`, characterized by
`Q (T v) f = h (A f̄, A v)` for the integral pairing `Q` with the standard module of the conjugate
parameter. -/
theorem exists_hermitianIntertwiner_of_map (ds : List ComplexCharacterData)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : InvariantPositiveForm ρ)
    (hh : ∀ (X : Matrix (Fin n) (Fin n) ℂ) v w,
      h.inner (π (1 ⊗ₜ X) v) w + h.inner v (π (1 ⊗ₜ X) w) = 0)
    (A : ComplexBlock.KFs n ds →ₗ[ℂ] V) (hA : IsComplexStandardIntertwining n ρ π ds A)
    (hA0 : A ≠ 0) :
    ∃ T : ComplexBlock.KFs n ds →ₗ[ℂ] ComplexBlock.KFs n (ds.map hermitianData),
      T ≠ 0 ∧
      IsComplexStandardIntertwining n (complexStandardRep n (ds.map hermitianData))
        (complexStandardLie n (ds.map hermitianData)) ds T := by
  let cs := ds.map conjugateData
  let hs := ds.map hermitianData
  let Q := hermitianPairing n ds
  let : InnerProductSpace.Core ℂ V := h.toInnerProductCore
  let Λ : ComplexBlock.KFs n ds →ₗ[ℂ] Module.Dual ℂ (ComplexBlock.KFs n cs) :=
    LinearMap.mk₂ ℂ (fun v f => h.inner (A (fromConjugateStandard ds f)) (A v))
      (fun v w f => by
        rw [map_add]
        exact InnerProductSpace.Core.inner_add_right _ (A v) (A w))
      (fun c v f => by
        rw [map_smul]
        exact InnerProductSpace.Core.inner_smul_right _ (A v))
      (fun v f g => by rw [map_add, map_add, h.add_left])
      (fun c v f => by
        rw [map_smulₛₗ, map_smul, h.smul_left]
        simp only [starRingEnd_apply, star_star, smul_eq_mul])
  have hΛapp (v : ComplexBlock.KFs n ds) (f : ComplexBlock.KFs n cs) :
      Λ v f = h.inner (A (fromConjugateStandard ds f)) (A v) := rfl
  have hΛK (k : Matrix.unitaryGroup (Fin n) ℂ) (v : ComplexBlock.KFs n ds) :
      Λ (complexStandardRep n ds k v) = (complexStandardRep n cs).dual k (Λ v) := by
    apply LinearMap.ext
    intro f
    rw [KFiniteDual.dual_apply_apply, hΛapp, hΛapp, fromConjugateStandard_rep, hA.map_rep,
      hA.map_rep]
    have e := h.invariant k (ρ k⁻¹ (A (fromConjugateStandard ds f))) (A v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    exact e
  have hQK (k : Matrix.unitaryGroup (Fin n) ℂ) (g : ComplexBlock.KFs n hs) :
      Q (complexStandardRep n hs k g) = (complexStandardRep n cs).dual k (Q g) := by
    apply LinearMap.ext
    intro f
    rw [KFiniteDual.dual_apply_apply]
    have e := integralPairing_principalSeriesRep (complexPositionCharacter hs)
      (complexPositionCharacter cs) k g (complexStandardRep n cs k⁻¹ f)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    exact e
  have gkds := isComplexGKModule_complexStandardModule n ds
  have gkcs := isComplexGKModule_complexStandardModule n cs
  have gkhs := isComplexGKModule_complexStandardModule n hs
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℂ]
      (complexStandardRep n cs).asModule :=
    KFiniteDual.isSemisimpleModule gkcs.1 gkcs.2.1
  have hblock := KFiniteDual.finiteDimensional_block gkcs.1 gkcs.2.1
    (isAdmissibleGKModule_principalSeriesRep (n := n) (complexPositionCharacter cs))
  let W : Subrepresentation (complexStandardRep n cs).dual :=
    { toSubmodule := LinearMap.range Q
      apply_mem_toSubmodule := by
        rintro k _ ⟨g, rfl⟩
        exact ⟨complexStandardRep n hs k g, hQK k g⟩ }
  have hW : ∀ w ∈ W, FiniteVectors.IsFiniteVector (complexStandardRep n cs).dual w := by
    rintro _ ⟨g, rfl⟩
    exact isFiniteVector_dual_of_equivariant Q hQK (gkhs.1 g)
  obtain ⟨sh, hhs⟩ := exists_normSq_complexPositionCharacter hs
  obtain ⟨sc, hc⟩ := exists_normSq_complexPositionCharacter cs
  have hsep : ∀ f, (∀ w ∈ W, w f = 0) → f = 0 := by
    intro f hf
    by_contra hne
    obtain ⟨g, hg⟩ := exists_integralPairing_ne_zero_left (hermitian_conjugate_mul' ds) hhs f hne
    exact hg (hf _ ⟨g, rfl⟩)
  have hrange (v : ComplexBlock.KFs n ds) : Λ v ∈ LinearMap.range Q :=
    KFiniteDual.mem_of_separating hblock W hW hsep
      (isFiniteVector_dual_of_equivariant Λ hΛK (gkds.1 v))
  have hQinj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    by_contra hne
    obtain ⟨f, hf⟩ := exists_integralPairing_ne_zero_right (hermitian_conjugate_mul' ds) hc g hne
    exact hf (by change Q g f = 0; rw [hg, LinearMap.zero_apply])
  let T : ComplexBlock.KFs n ds →ₗ[ℂ] ComplexBlock.KFs n hs :=
    (LinearEquiv.ofInjective Q hQinj).symm.toLinearMap ∘ₗ
      Λ.codRestrict (LinearMap.range Q) hrange
  have hT (v : ComplexBlock.KFs n ds) (f : ComplexBlock.KFs n cs) :
      Q (T v) f = h.inner (A (fromConjugateStandard ds f)) (A v) := by
    have e := congrArg Subtype.val
      ((LinearEquiv.ofInjective Q hQinj).apply_symm_apply
        (Λ.codRestrict (LinearMap.range Q) hrange v))
    rw [LinearEquiv.ofInjective_apply] at e
    exact congrArg (fun ℓ => ℓ f) e
  refine ⟨T, ?_, isComplexStandardIntertwining_of ?_ ?_⟩
  · intro hT0
    apply hA0
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply]
    apply h.definite
    have e := hT v (conjugateStandard ds v)
    rw [fromConjugateStandard_conjugateStandard, hT0, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply] at e
    exact e.symm
  · intro k v
    apply hQinj
    apply LinearMap.ext
    intro f
    rw [hQK, KFiniteDual.dual_apply_apply, hT, hT, ← hΛapp, ← hΛapp, hΛK,
      KFiniteDual.dual_apply_apply]
  · intro X v
    apply hQinj
    apply LinearMap.ext
    intro f
    have e := integralPairing_principalSeriesLie (hermitian_conjugate_mul' ds) X (T v) f
    change Q (complexStandardLie n hs (1 ⊗ₜ X) (T v)) f +
      Q (T v) (complexStandardLie n cs (1 ⊗ₜ X) f) = 0 at e
    rw [hT, fromConjugateStandard_lie ds X f, hA.map_lie] at e
    rw [hT, hA.map_lie]
    linear_combination hh X (A (fromConjugateStandard ds f)) (A v) - e

/-- A Langlands-ordered parameter `ds` with a nonzero standard intertwiner into a unitarizable
`(𝔤, K)`-module of `GL_n(ℂ)` is, up to order, its own Hermitian dual `ds.map hermitianData`. -/
theorem perm_hermitianData_of_map_unitarizable (ds : List ComplexCharacterData)
    (hn : ds.length = n) (horder : IsComplexLanglandsOrdered ds)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hU : IsComplexUnitarizableGKModule n ρ π)
    (A : ComplexBlock.KFs n ds →ₗ[ℂ] V) (hA0 : A ≠ 0)
    (hA : IsComplexStandardIntertwining n ρ π ds A) :
    ds.Perm (ds.map hermitianData) := by
  obtain ⟨h, hh⟩ := hU
  obtain ⟨T, hT0, hT⟩ := exists_hermitianIntertwiner_of_map ds h hh A hA hA0
  have hopen : (ds.map hermitianData).Pairwise (fun d e => d.exponent.re ≤ e.exponent.re) := by
    rw [List.pairwise_map]
    exact horder.imp fun h => by simpa only [hermitianData_re, neg_le_neg_iff] using h
  exact complexStandardOppositeOrderHom n ds (ds.map hermitianData) T hn
    (by simpa only [List.length_map] using hn) horder hopen hT0 hT

theorem prod_complexPositionCharacter (ds : List ComplexCharacterData) (z : ℂˣ) :
    ∏ i : Fin ds.length, complexPositionCharacter ds i z =
      (ds.map fun d => (d.character z : ℂ)).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    change ∏ i : Fin (ds.length + 1), complexPositionCharacter (d :: ds) i z = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih]
    rfl

theorem character_neg_one (d : ComplexCharacterData) :
    (d.character (-1) : ℂ) = (-1 : ℂ) ^ d.weight := by
  rw [d.character_eq]
  simp

/-- The central element `-1` of `U(n)` acts on the principal series of `ds` by the product of
the values of the characters at `-1`. -/
theorem complexStandardRep_neg_one (ds : List ComplexCharacterData) (f : ComplexBlock.KFs n ds) :
    complexStandardRep n ds (-1) f =
      (∏ i : Fin n, complexPositionCharacter ds i (-1)) • f := by
  apply Subtype.ext
  funext g
  rw [principalSeriesRep_apply_coe]
  change (f : Langlands.GeneralLinear n ℂ → ℂ) (g * Unitary.toUnits (-1)) =
    (∏ i : Fin n, complexPositionCharacter ds i (-1)) * (f : Langlands.GeneralLinear n ℂ → ℂ) g
  have key := f.2.1.2 (fun _ => -1) 1 g
  convert key using 2
  · apply Units.ext
    have h1 : ((-1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = -1 := rfl
    have h2 : (Matrix.diagonal fun _ : Fin n => (-1 : ℂ)) = -1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    simp [h1, h2]
  · simp [principalSeriesCharacter]

/-! ### The factor algebra -/

theorem neg_one_pow_natAbs_eq_zpow (l : ℤ) : (-1 : ℂ) ^ l.natAbs = (-1 : ℂ) ^ l := by
  rcases Int.natAbs_eq l with h | h
  · conv_rhs => rw [h]
    rw [zpow_natCast]
  · conv_rhs => rw [h]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

theorem hermitianData_mul_inverse (x x' : ComplexCharacterData) :
    (hermitianData x').mul (hermitianData x).inverse = conjugateData (x.mul x'.inverse) := by
  apply complexCharacterData_eq_of_weight_exponent
  · simp only [ComplexCharacterData.mul, ComplexCharacterData.inverse, hermitianData_weight,
      conjugateData]
    ring
  · simp only [ComplexCharacterData.mul, ComplexCharacterData.inverse, hermitianData,
      conjugateData, complexCharacterDataInv, map_add, map_neg]
    ring

theorem flatMap_map_perm_swap {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ) :
    (l₁.flatMap fun a => l₂.map (f a)).Perm (l₂.flatMap fun b => l₁.map fun a => f a b) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_bind, ← Multiset.coe_bind]
  simp only [← Multiset.map_coe]
  exact Multiset.bind_map_comm _ _

/-- The blocks of `ys' × (ys)^∨` are, up to order, the conjugates of those of `xs × (xs')^∨`, when
`ys'` and `ys` are reorderings of the Hermitian duals of `xs'` and `xs`. -/
theorem complexPairBlocks_perm_map_conjugateData {xs ys xs' ys' : List ComplexCharacterData}
    (hy : ys.Perm (xs.map hermitianData)) (hy' : ys'.Perm (xs'.map hermitianData)) :
    (complexPairBlocks ys' (ys.map ComplexCharacterData.inverse)).Perm
      ((complexPairBlocks xs (xs'.map ComplexCharacterData.inverse)).map conjugateData) := by
  refine (complexPairBlocks_perm hy' (hy.map _)).trans ?_
  have e1 : complexPairBlocks (xs'.map hermitianData)
      ((xs.map hermitianData).map ComplexCharacterData.inverse) =
      xs'.flatMap fun x' => xs.map fun x => conjugateData (x.mul x'.inverse) := by
    simp only [complexPairBlocks, List.flatMap_map, List.map_map, Function.comp_def,
      hermitianData_mul_inverse]
  have e2 : (complexPairBlocks xs (xs'.map ComplexCharacterData.inverse)).map conjugateData =
      xs.flatMap fun x => xs'.map fun x' => conjugateData (x.mul x'.inverse) := by
    simp only [complexPairBlocks, List.map_flatMap, List.map_map, Function.comp_def]
  rw [e1, e2]
  exact flatMap_map_perm_swap xs' xs fun x' x => conjugateData (x.mul x'.inverse)

theorem conj_lFactor_denominator_conjugateData (f : ComplexCharacterData) (z : ℂ) :
    conj ((conjugateData f).lFactor.denominator (conj z)) = f.lFactor.denominator z := by
  change conj (Complex.Gammaℂ (conj z + (conj f.exponent + ((-f.weight).natAbs : ℂ) / 2)))⁻¹ =
    (Complex.Gammaℂ (z + (f.exponent + (f.weight.natAbs : ℂ) / 2)))⁻¹
  rw [Int.natAbs_neg, map_inv₀, show conj z + (conj f.exponent + (f.weight.natAbs : ℂ) / 2) =
    conj (z + (f.exponent + (f.weight.natAbs : ℂ) / 2)) by
      rw [map_add, map_add, map_div₀, map_natCast, map_ofNat], Complex.Gammaℂ_conj,
    Complex.conj_conj]

theorem conj_complexLFactor_map_conjugateData (ds : List ComplexCharacterData) (z : ℂ) :
    conj ((complexLFactor (ds.map conjugateData)).denominator (conj z)) =
      (complexLFactor ds).denominator z := by
  rw [denominator_complexLFactor, denominator_complexLFactor, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  exact conj_lFactor_denominator_conjugateData f z

theorem conj_epsilon_conjugateData (f : ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    (z : ℂ) :
    conj ((conjugateData f).epsilon a c hc (conj z) : ℂ) =
      (-1 : ℂ) ^ f.weight * (f.epsilon a c hc z : ℂ) := by
  rw [ComplexCharacterData.coe_epsilon, ComplexCharacterData.coe_epsilon]
  have hχ : ((conjugateData f).character a : ℂ) = conj (f.character a : ℂ) := rfl
  have harg : ((‖(a : ℂ)‖ : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
    exact Real.pi_ne_zero.symm
  have hpow : ((‖(a : ℂ)‖ : ℝ) : ℂ) ^ (2 * (conj z - 1)) =
      conj (((‖(a : ℂ)‖ : ℝ) : ℂ) ^ (2 * (z - 1))) := by
    have e := Complex.cpow_conj _ (2 * (z - 1)) harg
    rw [Complex.conj_ofReal, map_mul, map_sub, map_one, map_ofNat] at e
    exact e
  have hI : conj (Complex.I ^ (conjugateData f).weight.natAbs) =
      (-1 : ℂ) ^ f.weight * Complex.I ^ f.weight.natAbs := by
    rw [map_pow, Complex.conj_I, show (conjugateData f).weight = -f.weight from rfl,
      Int.natAbs_neg, neg_pow, neg_one_pow_natAbs_eq_zpow]
  rw [map_mul, map_mul, map_mul, hχ, hpow, hI, Complex.conj_conj, Complex.conj_conj]
  have hc' : conj ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := Complex.conj_ofReal _
  simp only [hc']
  ring

theorem coe_complexEpsilon (ds : List ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    (s : ℂ) :
    (complexEpsilon ds a c hc s : ℂ) = (ds.map fun d => (d.epsilon a c hc s : ℂ)).prod := by
  rw [complexEpsilon, ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

theorem conj_complexEpsilon_map_conjugateData (ds : List ComplexCharacterData) (a : ℂˣ)
    (c : NNReal) (hc : 0 < c) (z : ℂ) :
    conj (complexEpsilon (ds.map conjugateData) a c hc (conj z) : ℂ) =
      (ds.map fun d => (-1 : ℂ) ^ d.weight).prod * (complexEpsilon ds a c hc z : ℂ) := by
  rw [coe_complexEpsilon, coe_complexEpsilon, map_list_prod, List.map_map, List.map_map,
    ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro f _
  exact conj_epsilon_conjugateData f a c hc z

theorem neg_one_zpow_inv_self (l : ℤ) : ((-1 : ℂ) ^ l)⁻¹ = (-1 : ℂ) ^ l := by
  rw [← neg_one_pow_natAbs_eq_zpow, ← inv_pow, inv_neg, inv_one]

/-- The product of the signs of the weights of the pair blocks of `xs × (xs')^∨`. -/
theorem prod_sign_complexPairBlocks (xs xs' : List ComplexCharacterData) :
    ((complexPairBlocks xs (xs'.map ComplexCharacterData.inverse)).map
        fun d => (-1 : ℂ) ^ d.weight).prod =
      (xs.map fun d => (-1 : ℂ) ^ d.weight).prod ^ xs'.length *
        (xs'.map fun d => (-1 : ℂ) ^ d.weight).prod ^ xs.length := by
  have hσ (x x' : ComplexCharacterData) :
      (-1 : ℂ) ^ (x.mul x'.inverse).weight = (-1 : ℂ) ^ x.weight * (-1 : ℂ) ^ x'.weight := by
    change (-1 : ℂ) ^ (x.weight + -x'.weight) = _
    rw [zpow_add₀ (by norm_num), zpow_neg, neg_one_zpow_inv_self]
  induction xs with
  | nil => simp [complexPairBlocks]
  | cons x xs ih =>
    rw [complexPairBlocks, List.flatMap_cons, ← complexPairBlocks, List.map_append,
      List.prod_append, ih, List.map_map, List.map_map]
    simp only [Function.comp_def, hσ, List.prod_map_mul, List.map_const', List.prod_replicate,
      List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_pow]
    ring

end Langlands.Archimedean.ComplexUnitary

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.LocalFactor.Archimedean Langlands.Archimedean Langlands.Archimedean.ComplexUnitary

/-- The scalar by which `-1` acts on a block with a complex Langlands parameter `ds` is the product
of the signs `(-1)^{l}` of the weights `l` of `ds`. -/
theorem centralSign_eq_of_isComplexLanglandsParameter {n : ℕ} {b : Block ℂ n}
    {ds : List ComplexCharacterData} (hp : IsComplexLanglandsParameter b ds) {c : ℂ}
    (hc : ∀ v, b.gkRep (-1) v = c • v) :
    c = (ds.map fun d => (-1 : ℂ) ^ d.weight).prod := by
  obtain ⟨hn, -, A, hA0, hA⟩ := hp
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra H
    push Not at H
    exact hA0 (LinearMap.ext H)
  have e := hA.map_rep (-1) v
  rw [complexStandardRep_neg_one, map_smul, hc] at e
  have hμ := smul_left_injective ℂ hv e
  subst hn
  rw [← hμ, prod_complexPositionCharacter]
  simp only [character_neg_one]

/-- The complex half of `UnitaryPairFactorConjugationStatement`. -/
theorem unitaryPairFactorConjugationFor_complex :
    UnitaryPairFactorConjugationFor ℂ complexParameterSystem := by
  intro a n t b b' hb hU hb' hU' c c' hc hc' xs ys xs' ys' hxs hys hxs' hys' z
  change List ComplexCharacterData at xs ys xs' ys'
  have hyx : ys.Perm xs := complexLanglandsParameter_perm hb hys hxs
  have hyx' : ys'.Perm xs' := complexLanglandsParameter_perm hb' hys' hxs'
  have hcx := centralSign_eq_of_isComplexLanglandsParameter hxs hc
  have hcx' := centralSign_eq_of_isComplexLanglandsParameter hxs' hc'
  obtain ⟨hn, hord, A, hA0, hA⟩ := hxs
  obtain ⟨hn', hord', A', hA0', hA'⟩ := hxs'
  have hxh : xs.Perm (xs.map hermitianData) :=
    perm_hermitianData_of_map_unitarizable xs hn hord hU A hA0 hA
  have hxh' : xs'.Perm (xs'.map hermitianData) :=
    perm_hermitianData_of_map_unitarizable xs' hn' hord' hU' A' hA0' hA'
  have H := complexPairBlocks_perm_map_conjugateData (hyx.trans hxh) (hyx'.trans hxh')
  refine ⟨?_, ?_⟩
  · change conj ((complexLFactor (complexPairBlocks ys' (ys.map ComplexCharacterData.inverse))).denominator
      (conj z)) =
      (complexLFactor (complexPairBlocks xs (xs'.map ComplexCharacterData.inverse))).denominator z
    rw [complexLFactor_perm H]
    exact conj_complexLFactor_map_conjugateData _ z
  · change conj (complexEpsilon (complexPairBlocks ys' (ys.map ComplexCharacterData.inverse)) a
        ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) (conj z) : ℂ) =
      c ^ t * c' ^ n * (complexEpsilon (complexPairBlocks xs (xs'.map ComplexCharacterData.inverse))
        a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z : ℂ)
    rw [complexEpsilon_perm _ _ _ _ H, conj_complexEpsilon_map_conjugateData, prod_sign_complexPairBlocks,
      hcx, hcx', hn, hn']

end Langlands.NormalizedIntertwining.Archimedean
