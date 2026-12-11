import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockCharacterEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSegmentQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDeterminantCharacterFunctional

/-! # Character evaluation on centered rank-one segment quotients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev rank (k : ℕ) := (k + 1) * 1
private abbrev shape (k : ℕ) := repeatedShape (n := rank k) k 1 Nat.one_pos rfl
private abbrev offsets (k : ℕ) (i : Fin (k + 1)) : ℂ := ((-(k : ℝ) / 2 + k - (i : ℕ) : ℝ) : ℂ)

/-- The irreducible quotient of a centered segment of rank-one characters has the
function model of the underlying determinant character, over either archimedean field. -/
def CenteredSegmentCharacterEvaluationStatement : Prop :=
  (∀ (k : ℕ) (δ : Block ℝ 1) (p : RealCharacterData) (J : Block ℝ (rank k)),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.character p] →
    IsRealUnitaryDiscreteBlock (.character p) →
    IsSegmentQuotient J δ k Nat.one_pos rfl (-(k : ℝ) / 2) →
    ∀ (v : J.KFinite) g, v.val g = (p.character (determinant g) : ℂ) * v.val 1) ∧
  (∀ (k : ℕ) (δ : Block ℂ 1) (p : ComplexCharacterData) (J : Block ℂ (rank k)),
    δ.IsIrreducibleAdmissible → IsComplexLanglandsParameter δ [p] → p.exponent.re = 0 →
    IsSegmentQuotient J δ k Nat.one_pos rfl (-(k : ℝ) / 2) →
    ∀ (v : J.KFinite) g, v.val g = (p.character (determinant g) : ℂ) * v.val 1)

private theorem eval_of_functional {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
    (hL : LanglandsQuotientImageFor F S) (k : ℕ) (δ : Block F 1)
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S δ t)
    (J : Block F (rank k)) (hJ : IsSegmentQuotient J δ k Nat.one_pos rfl (-(k : ℝ) / 2))
    (χ : Langlands.GeneralLinear (rank k) F →* ℂˣ)
    (hχ : ContMDiff (matrixModel F (rank k)) 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)))
    (L : inducedKFinite (B := shape k) (fun _ => δ) (offsets k) →ₗ[ℂ] ℂ) (hLne : L ≠ 0)
    (hLK : ∀ c v, L (inducedRep (B := shape k) (fun _ => δ) (offsets k) c v) =
      (χ (Unitary.toUnits c) : ℂ) • L v)
    (hLL : ∀ X v, L (inducedLie (B := shape k) (fun _ => δ) (offsets k) (1 ⊗ₜ X) v) =
      rightDerivative (matrixModel F (rank k)) X (fun g => (χ g : ℂ)) 1 • L v) :
    ∀ (v : J.KFinite) g, v.val g = (χ g : ℂ) * v.val 1 := by
  let ρ := inducedRep (B := shape k) (fun _ => δ) (offsets k)
  let π := inducedLie (B := shape k) (fun _ => δ) (offsets k)
  have hanti : Antitone (fun c : Fin (shape k).length => (offsets k c).re) := by
    intro i j hij
    simp only [offsets, Complex.ofReal_re]
    have hin : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    linarith
  obtain ⟨⟨P, hP, hreg⟩, hval⟩ := hL 1 (rank k) (shape k) (fun _ => δ) (fun _ => hδ) _ hanti
  obtain ⟨hker, hproper, hmax⟩ := hval (P.value _) ⟨P, hP, hreg, rfl⟩
  obtain ⟨hirr, q, hq, hqsurj⟩ := hJ
  change inducedKFinite (B := shape k) (fun _ => δ) (offsets k) →ₗ[ℂ] J.KFinite at q
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  have : Nontrivial J.KFinite := hirr.1.1
  have hkerq := eq_ker_of_largest_proper hqK hqL hirr.1
    (LinearMap.ne_zero_of_surjective hqsurj) hker hproper hmax
  have hstable : IsGKSubmodule ρ π (LinearMap.ker L) := by
    constructor
    · intro c v hv
      change L (ρ c v) = 0
      rw [hLK, LinearMap.mem_ker.mp hv, smul_zero]
    · intro Y v hv
      change L (π Y v) = 0
      induction Y using TensorProduct.inductionOn with
      | tmul c X =>
        have h : (c ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] Matrix (Fin (rank k)) (Fin (rank k)) F) =
            c • (1 ⊗ₜ X) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h, map_smul, LinearMap.smul_apply, map_smul, hLL, LinearMap.mem_ker.mp hv, smul_zero,
          smul_zero]
      | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY, add_zero]
  have hle : LinearMap.ker L ≤ LinearMap.ker q :=
    hkerq ▸ hmax _ hstable (fun ht => hLne (LinearMap.ker_eq_top.mp ht))
  intro v g
  obtain ⟨u, rfl⟩ := hqsurj v
  let u' : inducedKFinite (B := shape k) (fun _ => δ) (offsets k) := u
  change (q u').val g = (χ g : ℂ) * (q u').val 1
  apply blockCharacterEvaluation _ _ χ _ hχ _ _ g
  · intro c
    have h : ρ c u' - (χ (Unitary.toUnits c) : ℂ) • u' ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hLK, sub_self]
    have he := LinearMap.mem_ker.mp (hle h)
    rw [map_sub, map_smul, sub_eq_zero] at he
    exact (hqK c u').symm.trans he
  · intro X
    have h : π (1 ⊗ₜ X) u' - rightDerivative (matrixModel F (rank k)) X
        (fun g => (χ g : ℂ)) 1 • u' ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hLL, sub_self]
    have he := LinearMap.mem_ker.mp (hle h)
    rw [map_sub, map_smul, sub_eq_zero] at he
    exact (hqL (1 ⊗ₜ X) u').symm.trans he

private theorem real_centeredCharacter (k : ℕ) (δ : Block ℝ 1) (p : RealCharacterData)
    (J : Block ℝ (rank k)) (hδ : δ.IsIrreducibleAdmissible)
    (hp : IsRealLanglandsParameter δ [.character p]) (hunit : IsRealUnitaryDiscreteBlock (.character p))
    (hJ : IsSegmentQuotient J δ k Nat.one_pos rfl (-(k : ℝ) / 2)) :
    ∀ (v : J.KFinite) g, v.val g = (p.character (determinant g) : ℂ) * v.val 1 := by
  let cs := List.ofFn fun i : Fin (k + 1) => RealJacquetFrobenius.charData p.parity (p.exponent + offsets k i)
  have hcs : cs.map RealBlock.character = LeviTensor.realTwistedList (fun _ => .character p) (offsets k) := by
    simp only [cs, List.map_ofFn]
    rfl
  obtain ⟨e, he⟩ := LeviTensor.exists_realInducedEquiv (B := shape k) (fun _ => δ) (offsets k)
    (fun _ => .character p) (fun _ => hδ) (fun _ => hp) _ hcs
  obtain ⟨heK, heL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (LeviTensor.symm_mem_coefficientIntertwiners e he)
  obtain ⟨L, hLne, hLK, hLL⟩ := realDeterminantCharacterFunctional (rank k) cs p (by
    intro i hi x
    have hi' : i < cs.length := by simpa [rank, cs] using hi
    rw [RealJacquetFrobenius.realPositionCharacter_map_character cs i hi' x]
    simp only [cs, List.getElem_ofFn, RealJacquetFrobenius.charData_character_apply]
    rw [← RealJacquetFrobenius.charFun_mul_cpow _ _ _ x.ne_zero]
    have hp' : RealJacquetFrobenius.charFun p.parity p.exponent x = (p.character x : ℂ) :=
      (p.character_eq x).symm
    rw [hp']
    change (_ : ℂ) * _ = _ * (_ : ℂ) ^ _
    congr 2
    · simp [Real.norm_eq_abs]
    · simp only [rank, Nat.mul_one, offsets]
      push_cast
      ring)
  let χ := p.character.toMonoidHom.comp (determinant : Langlands.GeneralLinear (rank k) ℝ →* ℝˣ)
  refine eval_of_functional langlandsQuotientImage.1 k δ ⟨hδ, 0, .character p, hp, hunit, rfl⟩
    J hJ χ (contMDiff_realDetCharacter p) (L ∘ₗ e.symm.toLinearMap) ?_ ?_ ?_
  · intro h
    apply hLne
    ext v
    obtain ⟨u, rfl⟩ := e.symm.surjective v
    exact LinearMap.congr_fun h u
  · intro c v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heK, hLK, smul_eq_mul]
    rfl
  · intro X v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heL, hLL, smul_eq_mul]
    rfl

private theorem complex_centeredCharacter (k : ℕ) (δ : Block ℂ 1) (p : ComplexCharacterData)
    (J : Block ℂ (rank k)) (hδ : δ.IsIrreducibleAdmissible)
    (hp : IsComplexLanglandsParameter δ [p]) (hunit : p.exponent.re = 0)
    (hJ : IsSegmentQuotient J δ k Nat.one_pos rfl (-(k : ℝ) / 2)) :
    ∀ (v : J.KFinite) g, v.val g = (p.character (determinant g) : ℂ) * v.val 1 := by
  let cs := LeviTensor.complexTwistedList (fun _ => p) (offsets k)
  obtain ⟨e, he⟩ := LeviTensor.exists_complexInducedEquiv (B := shape k) (fun _ => δ) (offsets k)
    (fun _ => p) (fun _ => hδ) (fun _ => hp) cs rfl
  obtain ⟨heK, heL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (LeviTensor.symm_mem_coefficientIntertwiners e he)
  obtain ⟨Q, hQ, hQsurj⟩ := exists_characterBlock_quotient (N := rank k) cs p.character (by
    intro i hi z
    have hi' : i < cs.length := by simpa [rank, cs, LeviTensor.complexTwistedList] using hi
    rw [ComplexPermutation.complexPositionCharacter_eq_get cs i hi']
    simp only [cs, LeviTensor.complexTwistedList, List.get_eq_getElem, List.getElem_ofFn]
    rw [LeviTensor.character_complexTwist]
    congr 2
    simp only [rank, Nat.mul_one, offsets]
    push_cast
    ring)
  obtain ⟨hQK, hQL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hQ
  let b := characterBlock (n := rank k) p.character
  let E : b.KFinite →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := E ∘ₗ Q ∘ₗ e.symm.toLinearMap
  let χ := p.character.toMonoidHom.comp (determinant : Langlands.GeneralLinear (rank k) ℂ →* ℂˣ)
  have hLK c (v : b.KFinite) : b.gkRep c v =
      ComplexDeterminantTwist.detCharacter p.character (Unitary.toUnits c) • v := by
    obtain ⟨z, rfl⟩ := exists_eq_smul_characterVector p.character v
    rw [map_smul, gkRep_characterVector, smul_comm]
  have hLL X (v : b.KFinite) : b.gkLie (1 ⊗ₜ X) v = rightDerivative (matrixModel ℂ (rank k)) X
      (ComplexDeterminantTwist.detCharacter (n := rank k) p.character) 1 • v := by
    obtain ⟨z, rfl⟩ := exists_eq_smul_characterVector p.character v
    rw [map_smul, gkLie_characterVector, smul_comm]
  refine eval_of_functional langlandsQuotientImage.2 k δ
    ⟨hδ, (p.weight : ℝ) / 2, p, hp, hunit, rfl⟩ J hJ χ
    (ComplexDeterminantTwist.contMDiff_detCharacter p.character) L ?_ ?_ ?_
  · obtain ⟨u, hu⟩ := (hQsurj.comp e.symm.surjective) (characterVector p.character)
    intro h
    have heq := LinearMap.congr_fun h u
    change E (Q (e.symm u)) = 0 at heq
    change Q (e.symm u) = characterVector p.character at hu
    rw [hu] at heq
    change ComplexDeterminantTwist.detCharacter p.character
      (1 : Langlands.GeneralLinear (rank k) ℂ) = 0 at heq
    simp [ComplexDeterminantTwist.detCharacter_one] at heq
  · intro c v
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, heK]
    rw [hQK c (e.symm v)]
    change E (b.gkRep c (Q (e.symm v))) = _
    rw [hLK, map_smul]
    rfl
  · intro X v
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, heL]
    rw [hQL (1 ⊗ₜ X) (e.symm v)]
    change E (b.gkLie (1 ⊗ₜ X) (Q (e.symm v))) = _
    rw [hLL, map_smul]
    rfl

theorem centeredSegmentCharacterEvaluation : CenteredSegmentCharacterEvaluationStatement :=
  ⟨real_centeredCharacter, complex_centeredCharacter⟩

end Langlands.NormalizedIntertwining.Archimedean
