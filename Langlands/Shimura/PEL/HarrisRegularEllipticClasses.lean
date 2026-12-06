import Langlands.Shimura.PEL.HarrisEllipticDiagonalization
import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient
import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass

/-! # Ordinary classes in a regular elliptic Harris stable class -/

noncomputable section

open NumberField Algebra Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "sig" τ:max => (if τ = C.distinguished then n - 1 else n)

local notation "j₋" =>
  (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt C.rank_gt_one) Nat.zero_lt_one⟩ : Fin n)

variable {D} in
/-- In the diagonal order indexed by `i`, the `i`th root at the distinguished
place occupies the unique negative coordinate. -/
def harrisDiagonalOrder (d : I → Fin n → ℂ) (i : Fin n) (τ : I) : Fin n → ℂ :=
  if τ = C.distinguished then d τ ∘ Equiv.swap j₋ i else d τ

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
@[simp] theorem harrisDiagonalOrder_negative (d : I → Fin n → ℂ) (i : Fin n) :
    harrisDiagonalOrder C d i C.distinguished j₋ = d C.distinguished i := by
  simp [harrisDiagonalOrder]

omit [IsScalarTower E F A] in
private theorem stable_of_conj {γ δ : G} (h : IsConj γ δ) : IsStablyConjugate D γ δ :=
  (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)).map_isConj h

private theorem roots_of_diagonal_point {γ : G} {d : I → Fin n → ℂ}
    (h : ∀ τ, pointMatrices D C γ τ = diagonal (d τ)) (τ : I) :
    (pointMatrices D C γ τ).charpoly.roots = Finset.univ.val.map (d τ) := by
  apply charpoly_roots_eq_of_mul_eq_diagonal _ 1
  simp [h τ]

private theorem injective_of_regular_diagonal {γ : G} {d : I → Fin n → ℂ}
    (hγ : IsRegularSemisimple D C γ) (h : ∀ τ, pointMatrices D C γ τ = diagonal (d τ))
    (τ : I) : Function.Injective (d τ) := by
  have hr := hγ τ
  rw [roots_of_diagonal_point D C h τ] at hr
  exact fun i j hij => Multiset.inj_on_of_nodup_map hr i (Finset.mem_univ i)
    j (Finset.mem_univ j) hij

private theorem exists_eigenvalue_permutation {d e : Fin n → ℂ}
    (he : Function.Injective e) (h : Finset.univ.val.map e = Finset.univ.val.map d) :
    ∃ p : Equiv.Perm (Fin n), e = d ∘ p := by
  have hm (i : Fin n) : e i ∈ Finset.univ.val.map d := by
    rw [← h]
    exact Multiset.mem_map_of_mem e (Finset.mem_univ i)
  choose p hp using fun i => Multiset.mem_map.mp (hm i)
  have hp' (i : Fin n) := (hp i).2
  have hinj : Function.Injective p := fun i j h => he (by rw [← hp' i, ← hp' j, h])
  exact ⟨Equiv.ofBijective p hinj.bijective_of_finite, funext fun i => (hp' i).symm⟩

private theorem stable_of_diagonal_permutation {γ δ : G} {d e : I → Fin n → ℂ}
    (hγ : ∀ τ, pointMatrices D C γ τ = diagonal (d τ))
    (hδ : ∀ τ, pointMatrices D C δ τ = diagonal (e τ))
    (hc : multiplier σ γ = multiplier σ δ)
    (p : I → Equiv.Perm (Fin n)) (hp : ∀ τ, e τ = d τ ∘ p τ) :
    IsStablyConjugate D γ δ := by
  apply isStablyConjugate_of_placewise_isConj D C hc
  intro τ
  symm
  refine isConj_iff.mpr ⟨signaturePermutationUnit (p τ), mul_inv_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change (signaturePermutationUnit (p τ)).val * pointMatrices D C δ τ =
    pointMatrices D C γ τ * (signaturePermutationUnit (p τ)).val
  rw [hγ τ, hδ τ, hp τ, diagonal_mul_signaturePermutationUnit]

private theorem conj_of_diagonal_signature_permutation {γ δ : G} {d e : I → Fin n → ℂ}
    (hγ : ∀ τ, pointMatrices D C γ τ = diagonal (d τ))
    (hδ : ∀ τ, pointMatrices D C δ τ = diagonal (e τ))
    (p : I → Equiv.Perm (Fin n)) (hp : ∀ τ, e τ = d τ ∘ p τ)
    (hfix : p C.distinguished j₋ = j₋) :
    IsConj γ δ := by
  have hn := Nat.zero_lt_of_lt C.rank_gt_one
  have hs : p ∈ harrisSignatureWeylSubgroup C.distinguished hn := hfix
  have hpS := (mem_harrisSignatureWeylSubgroup_iff C.distinguished hn p).mp hs
  symm
  apply isConj_of_placewise_signatureUnitary D C
  intro τ
  let P := signaturePermutationUnit (p τ)
  have hP : P.valᴴ * signatureMatrix n (sig τ) * P.val = signatureMatrix n (sig τ) := by
    change (signaturePermutationUnit (p τ)).valᴴ * signatureMatrix n (sig τ) *
      (signaturePermutationUnit (p τ)).val = _
    rw [signatureMatrix, signaturePermutationUnit_gram]
    congr 1
    funext j
    simp [hpS]
  refine ⟨⟨P, mem_signatureUnitary_of_conjTranspose_mul P hP⟩, ?_⟩
  change (signaturePermutationUnit (p τ)).val * pointMatrices D C δ τ =
    pointMatrices D C γ τ * (signaturePermutationUnit (p τ)).val
  rw [hγ τ, hδ τ, hp τ, diagonal_mul_signaturePermutationUnit]

private theorem diagonal_negative_eq_of_positive_conjugator
    {γ δ x : G} {d e : Fin n → ℂ}
    (hγ : pointMatrices D C γ C.distinguished = diagonal d)
    (hδ : pointMatrices D C δ C.distinguished = diagonal e)
    (hx : x * γ = δ * x) (hpos : 0 < (multiplier σ x : ℝ)) :
    d j₋ = e j₋ := by
  let k := pointMatrixUnitAt D C x C.distinguished
  let v : Fin n → ℂ := k.val *ᵥ Pi.single j₋ 1
  have hv : v ≠ 0 := by
    intro hv₀
    have hv₁ := congrFun (eq_zero_of_unit_mulVec_eq_zero k hv₀) j₋
    simp at hv₁
  have hgram : k.valᴴ * signatureMatrix n (n - 1) * k.val =
      (((multiplier σ x : ℝˣ) : ℝ) : ℂ) • signatureMatrix n (n - 1) := by
    simpa [k] using conjTranspose_pointMatrices_similitude D C x C.distinguished
  have hform := dotProduct_gram_mulVec k.val (signatureMatrix n (n - 1))
    (Pi.single j₋ 1) (Pi.single j₋ 1)
  change _ = star v ⬝ᵥ (signatureMatrix n (n - 1) *ᵥ v) at hform
  have hentry : signatureMatrix n (n - 1) j₋ j₋ = -1 := by simp [signatureMatrix]
  rw [hgram, single_dotProduct_mulVec_single, Matrix.smul_apply, hentry] at hform
  have hneg : (star v ⬝ᵥ (signatureMatrix n (n - 1) *ᵥ v)).re < 0 := by
    rw [← hform]
    simpa using neg_neg_of_pos hpos
  have hvlast : v j₋ ≠ 0 := by
    intro hvzero
    have hpos' := re_signatureForm_pos (r := n - 1) hv fun j hj => by
      have he : j = j₋ := Fin.ext (by
        change j.val = n - 1
        have := j.isLt
        omega)
      exact he ▸ hvzero
    exact (not_lt_of_ge hpos'.le) hneg
  have hmat : k.val * diagonal d = diagonal e * k.val := by
    have h := congrArg (fun q => pointMatrices D C q C.distinguished) hx
    simpa only [k, pointMatrices_mul, Pi.mul_apply, pointMatrixUnitAt_val, hγ, hδ] using h
  have hj := congrArg (fun M : M₀ => M j₋ j₋) hmat
  change (k.val * diagonal d) j₋ j₋ = (diagonal e * k.val) j₋ j₋ at hj
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hj
  have hk : k.val j₋ j₋ ≠ 0 := by
    simpa [v, Matrix.mulVec_single] using hvlast
  exact mul_left_cancel₀ hk (hj.trans (mul_comm _ _))

private theorem regular_of_stable {γ δ : G} (h : IsStablyConjugate D γ δ)
    (hr : IsRegularSemisimple D C γ) : IsRegularSemisimple D C δ := by
  intro τ
  rw [← charpoly_eq_of_isStablyConjugate D C h τ]
  exact hr τ

private theorem conj_rankTwo_diagonalOrders
    (D₂ : CentralSimpleUnitaryData E F A 2)
    (C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ)
    (hplace : ∀ τ : I, τ = C₂.distinguished) {d : I → Fin 2 → ℂ}
    {g : Fin 2 → AlgebraInvolution.Points D₂.rationalInvolution ℝ}
    (hg : ∀ i τ, pointMatrices D₂ C₂ (g i) τ = diagonal (harrisDiagonalOrder C₂ d i τ))
    (i j : Fin 2) : IsConj (g i) (g j) := by
  have hlast : (⟨2 - 1, Nat.sub_lt (Nat.zero_lt_of_lt C₂.rank_gt_one) Nat.zero_lt_one⟩ :
      Fin 2) = 1 := rfl
  have h₁ (τ : I) : pointMatrices D₂ C₂ (g 1) τ = diagonal (d τ) := by
    simp [hg, harrisDiagonalOrder, hlast]
  have h₀ (τ : I) : pointMatrices D₂ C₂ (g 0) τ = diagonal (d τ ∘ Equiv.swap 0 1) := by
    rw [hg, harrisDiagonalOrder, ite_eq_left (hplace τ), hlast, Equiv.swap_comm 1 0]
  have hswap := isConj_of_rankTwoDiagonalExchange D₂ C₂ hplace h₁ h₀
  fin_cases i <;> fin_cases j <;> first | exact IsConj.refl _ | exact hswap | exact hswap.symm

/-- A regular elliptic stable class has representatives indexed by the root
in the negative coordinate. The indices describe distinct real classes
outside the single-place signature `(1,1)` case, where both indices
describe the same class. -/
def HarrisRegularEllipticClassesStatement : Prop :=
  ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
    ∃ (d : I → Fin n → ℂ) (g : Fin n → G),
      (∀ τ, (pointMatrices D C γ τ).charpoly.roots = Finset.univ.val.map (d τ)) ∧
      (∀ τ, Function.Injective (d τ)) ∧
      (∀ i τ, pointMatrices D C (g i) τ = diagonal (harrisDiagonalOrder C d i τ)) ∧
      (∀ i, IsStablyConjugate D γ (g i)) ∧
      (∀ δ : G, IsStablyConjugate D γ δ → ∃ i, IsConj (g i) δ) ∧
      ∀ i j, IsConj (g i) (g j) ↔ i = j ∨ (n = 2 ∧ ∀ τ : I, τ = C.distinguished)

theorem harrisRegularEllipticClasses : HarrisRegularEllipticClassesStatement D C := by
  intro γ hreg hell
  obtain ⟨x, d, hconj, hx, hd⟩ :=
    harrisEllipticDiagonalization D C γ (IsRegularSemisimple.isSemisimple D C hreg) hell
  have hxst := stable_of_conj D hconj
  have hroot := roots_of_diagonal_point D C hx
  have hinj := injective_of_regular_diagonal D C (regular_of_stable D C hxst hreg) hx
  let s (i : Fin n) (τ : I) : Equiv.Perm (Fin n) :=
    if τ = C.distinguished then Equiv.swap j₋ i else 1
  have hs (i : Fin n) (τ : I) : harrisDiagonalOrder C d i τ = d τ ∘ s i τ := by
    by_cases h : τ = C.distinguished <;> simp [harrisDiagonalOrder, s, h]
  have hdist (i : Fin n) : s i C.distinguished j₋ = i := by simp [s]
  choose g hgc hg using fun i => exists_harris_diagonal_point D C (harrisDiagonalOrder C d i)
    (multiplier σ γ) (fun τ j => by rw [hs]; exact hd τ (s i τ j))
  have hgs i : IsStablyConjugate D γ (g i) := by
    refine IsConj.trans hxst (stable_of_diagonal_permutation D C hx (hg i) ?_ (s i) (hs i))
    rw [hgc i, multiplier_eq_of_isStablyConjugate D hxst]
  refine ⟨d, g, fun τ => (charpoly_eq_of_isStablyConjugate D C hxst τ) ▸ hroot τ,
    hinj, hg, hgs, ?_, ?_⟩
  · intro δ hδ
    have hr := regular_of_stable D C hδ hreg
    obtain ⟨y, e, hyc, hy, -⟩ := harrisEllipticDiagonalization D C δ
      (IsRegularSemisimple.isSemisimple D C hr) ((isElliptic_iff_of_isStablyConjugate D C hδ).mp hell)
    have hys : IsStablyConjugate D γ y := IsConj.trans hδ (stable_of_conj D hyc)
    have hyx : IsStablyConjugate D y x := IsConj.trans (IsConj.symm hys) hxst
    have hre := roots_of_diagonal_point D C hy
    have heinj := injective_of_regular_diagonal D C (regular_of_stable D C hys hreg) hy
    choose p hp using fun τ => exists_eigenvalue_permutation (d := d τ) (heinj τ) (by
      rw [← hre τ, ← hroot τ, charpoly_eq_of_isStablyConjugate D C hyx τ])
    let i := p C.distinguished j₋
    let q (τ : I) := (p τ).trans (s i τ).symm
    have hq (τ : I) : e τ = harrisDiagonalOrder C d i τ ∘ q τ := by
      rw [hp τ, hs i τ]
      funext j
      simp [q]
    have hqfix : q C.distinguished j₋ = j₋ :=
      (s i C.distinguished).symm_apply_eq.mpr (hdist i).symm
    exact ⟨i, (conj_of_diagonal_signature_permutation D C (hg i) hy q hq hqfix).trans hyc.symm⟩
  · intro i j
    constructor
    · intro hij
      obtain ⟨k, hk⟩ := isConj_iff.mp hij
      rcases lt_or_gt_of_ne (multiplier σ k).ne_zero with hneg | hpos
      · exact Or.inr (rankTwo_singlePlace_of_multiplier_neg D C k hneg)
      · left
        have he := diagonal_negative_eq_of_positive_conjugator D C (hg i C.distinguished)
          (hg j C.distinguished) (mul_inv_eq_iff_eq_mul.mp hk) hpos
        exact hinj C.distinguished (by simpa only [harrisDiagonalOrder_negative] using he)
    · rintro (rfl | ⟨h₂, hplace⟩)
      · exact IsConj.refl _
      · subst n
        exact conj_rankTwo_diagonalOrders D C hplace hg i j

end Langlands.Shimura.KottwitzReal
