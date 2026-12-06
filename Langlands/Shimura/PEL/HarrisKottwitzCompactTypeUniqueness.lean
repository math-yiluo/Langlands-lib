import Langlands.Algebra.LieWeightCenterProjection
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Langlands.Representation.Archimedean.UpperVermaCharacter
import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementLieGroup

/-! # Uniqueness of the compact-complement type -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Archimedean.SpecialLinearWeights
open Langlands.Automorphic.ComplexPlaceParameter
open LieAlgebra.SpecialLinear (sl)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section HighestWeights

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "L" => (I → Mat)
local notation "E" => fun (i : I) (p q : Fin n) => (Pi.single i (Matrix.single p q (1 : ℂ)) : L)

private def gradingElement : L := fun _ => Matrix.diagonal fun p => -(p.val : ℂ)

omit [Fintype I] in
private theorem bracket_gradingElement (i : I) (p q : Fin n) :
    ⁅(gradingElement : L), E i p q⁆ = ((q.val : ℂ) - p.val) • E i p q := by
  funext j
  change ⁅(gradingElement : L) j, (Pi.single i (Matrix.single p q (1 : ℂ)) : L) j⁆ =
    ((q.val : ℂ) - p.val) • (Pi.single i (Matrix.single p q (1 : ℂ)) : L) j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, LieRing.of_associative_ring_bracket]
    ext a b
    simp only [gradingElement, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply]
    by_cases ha : p = a <;> by_cases hb : q = b
    · subst a
      subst b
      simp
      ring
    all_goals simp [ha, hb]
  · rw [Pi.single_eq_of_ne hj, lie_zero, smul_zero]

omit [Fintype I] in
private theorem commute_diag (i j : I) (p q : Fin n) : ⁅E i p p, E j q q⁆ = 0 := by
  funext k
  change ⁅(Pi.single i (Matrix.single p p (1 : ℂ)) : L) k,
    (Pi.single j (Matrix.single q q (1 : ℂ)) : L) k⁆ = 0
  by_cases hi : k = i
  · subst k
    rw [Pi.single_eq_same]
    by_cases hj : i = j
    · subst j
      rw [Pi.single_eq_same, ← Matrix.diagonal_single, ← Matrix.diagonal_single,
        LieRing.of_associative_ring_bracket, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp [mul_comm]
    · rw [Pi.single_eq_of_ne hj, lie_zero]
  · rw [Pi.single_eq_of_ne hi, zero_lie]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ξ : (I → Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V)

omit [Fintype I] in
private theorem antitone_of_highest {v : V} (hv : v ≠ 0) {μ : I → Fin n → ℂ}
    (hup : ∀ i p q, p < q → ξ (E i p q) v = 0)
    (hdiag : ∀ i p, ξ (E i p p) v = μ i p • v) (i : I) :
    Antitone (fun p => (μ i p).re) := by
  intro p q hpq
  rcases lt_or_eq_of_le hpq with h | rfl
  · let σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V :=
      ξ.comp ((matrixFactorLieInclusion (fun _ : I => n) i).comp (sl (Fin n) ℂ).incl)
    have hdiagPair (k : Fin n) : σ (Ed k) v =
        (μ i k - μ i (zeroIdx k)) • v := by
      change ξ (Pi.single i ((Ed k : sl (Fin n) ℂ) : Mat)) v = _
      rw [val_Ed, Pi.single_sub, map_sub, LinearMap.sub_apply, hdiag, hdiag, sub_smul]
    have hraise : σ (Eoff p q) v = 0 := by
      change ξ (Pi.single i ((Eoff p q : sl (Fin n) ℂ) : Mat)) v = _
      simpa only [val_Eoff, ite_eq_right h.ne] using hup i p q h
    have h1 : σ (Eoff p q) * σ (Eoff q p) - σ (Eoff q p) * σ (Eoff p q) =
        σ (Ed p - Ed q) := by
      rw [map_lie_eq, lie_Eoff_Eoff h.ne]
    have h2 : σ (Ed p - Ed q) * σ (Eoff p q) - σ (Eoff p q) * σ (Ed p - Ed q) =
        2 • σ (Eoff p q) := by
      rw [map_lie_eq, lie_diag_Eoff _ _ (val_Ed_sub_Ed p q), map_smul]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h.ne, Pi.single_eq_of_ne h.ne.symm,
        sub_zero, zero_sub]
      rw [sub_neg_eq_add, ← two_smul ℂ (1 : ℂ), smul_eq_mul, mul_one, ofNat_smul_eq_nsmul]
    have h3 : σ (Ed p - Ed q) * σ (Eoff q p) - σ (Eoff q p) * σ (Ed p - Ed q) =
        -(2 • σ (Eoff q p)) := by
      rw [map_lie_eq, lie_diag_Eoff _ _ (val_Ed_sub_Ed p q), map_smul]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h.ne, Pi.single_eq_of_ne h.ne.symm,
        sub_zero, zero_sub, ← neg_add', neg_smul]
      rw [← two_smul ℂ (1 : ℂ), smul_eq_mul, mul_one, ofNat_smul_eq_nsmul]
    have hh : σ (Ed p - Ed q) v = (μ i p - μ i q) • v := by
      rw [map_sub, LinearMap.sub_apply, hdiagPair, hdiagPair, zeroIdx_eq q p,
        ← sub_smul, sub_sub_sub_cancel_right]
    obtain ⟨k, hk⟩ := (GLReynolds.sl2_nat h1 h2 h3 hv hh hraise).1
    have hk' := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.natCast_re] at hk'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rfl

private theorem exists_product_highestWeight [Nontrivial V] :
    ∃ (v : V) (μ : I → Fin n → ℂ), v ≠ 0 ∧
      (∀ i p q, p < q → ξ (E i p q) v = 0) ∧ (∀ i p, ξ (E i p p) v = μ i p • v) ∧
      (∀ i, Antitone (fun p => (μ i p).re)) := by
  classical
  let H : L := gradingElement
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ξ H)
  have hfin := Module.End.finite_hasEigenvalue (ξ H)
  obtain ⟨c, hc, hmax⟩ := hfin.toFinset.exists_max_image Complex.re
    ⟨a, hfin.mem_toFinset.mpr ha⟩
  rw [Set.Finite.mem_toFinset] at hc
  let S := (ξ H).eigenspace c
  let T (ip : I × Fin n) := ξ (E ip.1 ip.2 ip.2)
  have hT (ip jp : I × Fin n) : Commute (T ip) (T jp) :=
    commute_of_lie_eq_zero ξ (commute_diag ip.1 jp.1 ip.2 jp.2)
  have hstay (ip : I × Fin n) (v : V) (hv : v ∈ S) : T ip v ∈ S := by
    have hbr : ⁅H, E ip.1 ip.2 ip.2⁆ = 0 := by
      rw [bracket_gradingElement, sub_self, zero_smul]
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, (commute_of_lie_eq_zero ξ hbr).eq, Module.End.mul_apply, he, map_smul]
  obtain ⟨v, hvS, hv, hweights⟩ := exists_common_eigenvector T hT Finset.univ S hc
    (fun i _ w hw => hstay i w hw)
  choose μ hμ using fun (i : I) (p : Fin n) => hweights (i, p) (Finset.mem_univ _)
  have hup (i : I) (p q : Fin n) (hpq : p < q) : ξ (E i p q) v = 0 := by
    by_contra hne
    have hbr : ξ H * ξ (E i p q) - ξ (E i p q) * ξ H = ((q.val : ℂ) - p.val) • ξ (E i p q) := by
      rw [map_lie_eq, bracket_gradingElement, map_smul]
    have he := eigen_shift hbr (Module.End.mem_eigenspace_iff.mp hvS)
    have hev : (ξ H).HasEigenvalue (c + ((q.val : ℂ) - p.val)) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hne⟩)
    have hle := hmax _ (hfin.mem_toFinset.mpr hev)
    have hlt : (p.val : ℝ) < q.val := by exact_mod_cast hpq
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hle
    linarith
  exact ⟨v, μ, hv, hup, hμ, antitone_of_highest ξ hv hup hμ⟩

omit [Fintype I] [FiniteDimensional ℂ V] in
private theorem upperCharacter_at_place {v : V} (hv : v ≠ 0) {μ : I → Fin n → ℂ}
    (hup : ∀ i p q, p < q → ξ (E i p q) v = 0)
    (hdiag : ∀ i p, ξ (E i p p) v = μ i p • v) (i : I) (z : VermaGL.center n) {c : ℂ}
    (hc : UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (matrixFactorLieInclusion (fun _ : I => n) i))
      z = c • 1) :
    VermaShifted.upperCharacter n (μ i) z = c := by
  let η := ξ.comp (matrixFactorLieInclusion (fun _ : I => n) i)
  have h := VermaShifted.upperCharacter_action n (μ i) (UniversalEnvelopingAlgebra.lift ℂ η) v
    (fun p q h => by
      rw [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hup i p q h)
    (fun p => by
      rw [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hdiag i p) z
  change UniversalEnvelopingAlgebra.lift ℂ η z = c • 1 at hc
  rw [hc, LinearMap.smul_apply, Module.End.one_apply] at h
  exact (smul_left_injective ℂ hv h).symm

private theorem upperCharacter_injective_of_antitone
    {μ ν : Fin n → ℂ} (hμ : Antitone (fun p => (μ p).re)) (hν : Antitone (fun p => (ν p).re))
    (hchar : VermaShifted.upperCharacter n μ = VermaShifted.upperCharacter n ν) : μ = ν := by
  have sorted (f : Fin n → ℂ) (hf : Antitone (fun p => (f p).re)) :
      (List.ofFn fun p => f p + rho n p).Pairwise (fun a b => b.re < a.re) := by
    apply List.pairwise_ofFn.mpr
    intro p q hpq
    simp only [Complex.add_re]
    apply add_lt_add_of_le_of_lt (hf hpq.le)
    have hd : rho n p - rho n q = (q.val : ℂ) - (p.val : ℂ) := by unfold rho; ring
    have hr := congrArg Complex.re hd
    simp only [Complex.sub_re, Complex.natCast_re] at hr
    have hlt : (p.val : ℝ) < q.val := by exact_mod_cast hpq
    linarith
  let _ : Std.Antisymm (fun a b : ℂ => b.re < a.re) :=
    ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  have hp := (VermaShifted.upperCharacter_eq_iff n μ ν).mp hchar
  have hl := List.Perm.eq_of_pairwise' (sorted μ hμ) (sorted ν hν) hp
  exact funext fun p => add_right_cancel (congrFun (List.ofFn_injective hl) p)

omit [FiniteDimensional ℂ V] in
private theorem gradingElement_apply_highest {v : V} {μ : I → Fin n → ℂ}
    (hdiag : ∀ i p, ξ (E i p p) v = μ i p • v) :
    ξ (gradingElement : L) v = (∑ i, ∑ p, -(p.val : ℂ) * μ i p) • v := by
  have hG : (gradingElement : L) = ∑ i : I, ∑ p : Fin n, -(p.val : ℂ) • E i p p := by
    funext j
    change Matrix.diagonal (fun p : Fin n => -(p.val : ℂ)) =
      (∑ i : I, ∑ p : Fin n, -(p.val : ℂ) •
        (Pi.single i (Matrix.single p p (1 : ℂ)) : L)) j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [Matrix.sum_single_eq_diagonal]
    · intro i _ hi
      exact Finset.sum_eq_zero fun p _ => by rw [Pi.single_eq_of_ne hi.symm, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  simp only [hG, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hdiag,
    smul_smul, Finset.sum_smul]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ψ : (I → Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ W)

private theorem productLie_equiv_of_place_characters
    (hξ : IsIrreducibleLieRepresentation ξ) (hψ : IsIrreducibleLieRepresentation ψ)
    (hχ : ∀ i, HasCommonInfinitesimalCharacter
      (ξ.comp (matrixFactorLieInclusion (fun _ : I => n) i))
      (ψ.comp (matrixFactorLieInclusion (fun _ : I => n) i))) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ Y v, e (ξ Y v) = ψ Y (e v) := by
  let _ : Nontrivial V := hξ.1
  let _ : Nontrivial W := hψ.1
  obtain ⟨v, μ, hv, hvup, hvdiag, hμ⟩ := exists_product_highestWeight ξ
  obtain ⟨w, ν, hw, hwup, hwdiag, hν⟩ := exists_product_highestWeight ψ
  have hwts : μ = ν := funext fun i => by
    apply upperCharacter_injective_of_antitone (hμ i) (hν i)
    ext z
    obtain ⟨c, hξc, hψc⟩ := hχ i z
    exact (upperCharacter_at_place ξ hv hvup hvdiag i z hξc).trans
      (upperCharacter_at_place ψ hw hwup hwdiag i z hψc).symm
  subst ν
  let g (ipq : Σ _ : I, Fin n × Fin n) : ℝ := (ipq.2.2.val : ℝ) - ipq.2.1.val
  let l := LieWeightProjection.weightOrderedIndices (fun ipq => -g ipq)
  let e := List.Nodup.getEquivOfForallMemList l
    (LieWeightProjection.weightOrderedIndices_nodup (fun ipq => -g ipq))
    (LieWeightProjection.mem_weightOrderedIndices (fun ipq => -g ipq))
  let B := (Pi.basis fun _ : I => Matrix.stdBasis ℂ (Fin n) (Fin n)).reindex e.symm
  have hB (k : Fin l.length) : B k = E (e k).1 (e k).2.1 (e k).2.2 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basis_apply]
    congr 1
    exact Matrix.stdBasis_eq_single ℂ (e k).2.1 (e k).2.2
  have hmono : Monotone (g ∘ e) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · have hpair := LieWeightProjection.weightOrderedIndices_pairwise (fun ipq => -g ipq)
      exact neg_le_neg_iff.mp (List.pairwise_iff_getElem.mp hpair i j i.isLt j.isLt h)
    · rfl
  have hbracket (k : Fin l.length) : ⁅(gradingElement : L), B k⁆ = ((g ∘ e) k : ℂ) • B k := by
    rw [hB, bracket_gradingElement]
    simp [g]
  have hscalar (k : Fin l.length) (hk : 0 ≤ (g ∘ e) k) :
      ∃ s : ℂ, ξ (B k) v = s • v ∧ ψ (B k) w = s • w := by
    have hp : (e k).2.1 ≤ (e k).2.2 := by
      have h := sub_nonneg.mp hk
      exact_mod_cast h
    rw [hB]
    rcases lt_or_eq_of_le hp with h | h
    · exact ⟨0, by simpa only [zero_smul] using (hvup _ _ _ h),
        by simpa only [zero_smul] using (hwup _ _ _ h)⟩
    · rw [h]
      exact ⟨μ (e k).1 (e k).2.2, hvdiag _ _, hwdiag _ _⟩
  obtain ⟨T, _, hT⟩ := exists_intertwiner_of_matching_highest_vectors ξ ψ hξ hψ v w hv hw
    gradingElement (∑ i, ∑ p, -(p.val : ℂ) * μ i p)
    (gradingElement_apply_highest ξ hvdiag) (gradingElement_apply_highest ψ hwdiag)
    B (g ∘ e) hmono hbracket hscalar
  exact ⟨T, hT⟩

end HighestWeights

universe u a h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  (R : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R.action))
  (R' : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X' : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R'.action))
  {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]
  (ζ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V₀)

/-- Two irreducible finite-dimensional complement types obtained from full compact-finite
spaces of prescribed infinitesimal character have equivalent compact-complement actions. -/
def HarrisCompactTypeUniquenessStatement [Finite I] [Nontrivial V₀]
    [FiniteDimensional ℂ X.toSubmodule] [FiniteDimensional ℂ X'.toSubmodule] : Prop :=
  X.toSubmodule ≤ (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule →
  X'.toSubmodule ≤ (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R'.action)).toSubmodule →
  IsAtom X → IsAtom X' →
  HasCommonInfinitesimalCharacter ζ R.lie → HasCommonInfinitesimalCharacter ζ R'.lie →
  ∃ e : X.toSubmodule ≃ₗ[ℂ] X'.toSubmodule,
    ∀ c v, e (X.toRepresentation c v) = X'.toRepresentation c (e v)

theorem harrisCompactTypeUniqueness_statement [Finite I] [Nontrivial V₀]
    [FiniteDimensional ℂ X.toSubmodule] [FiniteDimensional ℂ X'.toSubmodule] :
    HarrisCompactTypeUniquenessStatement n d R X R' X' ζ := by
  intro hX hX' hA hA' hR hR'
  let _ : Fintype {i : I // i ≠ d} := Fintype.ofFinite _
  let ξ := harrisMatrixComplementLieAction n d R X hX
  let ψ := harrisMatrixComplementLieAction n d R' X' hX'
  have hχ (i : {i : I // i ≠ d}) : HasCommonInfinitesimalCharacter
      (ξ.comp (matrixFactorLieInclusion (fun _ : {i : I // i ≠ d} => n) i))
      (ψ.comp (matrixFactorLieInclusion (fun _ : {i : I // i ≠ d} => n) i)) := by
    have hi : ξ.comp (matrixFactorLieInclusion (fun _ : {i : I // i ≠ d} => n) i) =
        harrisMatrixCompactPlaceLieAction n d R X.toSubmodule
          (fun c _ hv => X.apply_mem_toSubmodule c hv) hX i.val i.property :=
      LieHom.ext fun Z => harrisMatrixComplementLieAction_single n d R X hX i Z
    have hi' : ψ.comp (matrixFactorLieInclusion (fun _ : {i : I // i ≠ d} => n) i) =
        harrisMatrixCompactPlaceLieAction n d R' X'.toSubmodule
          (fun c _ hv => X'.apply_mem_toSubmodule c hv) hX' i.val i.property :=
      LieHom.ext fun Z => harrisMatrixComplementLieAction_single n d R' X' hX' i Z
    rw [hi, hi']
    intro z
    obtain ⟨c, hc, hF⟩ := harrisMatrixComplementInfinitesimal_statement n d R X.toSubmodule
      (fun c _ hv => X.apply_mem_toSubmodule c hv) hX i.val i.property ζ hR z
    obtain ⟨c', hc', hF'⟩ := harrisMatrixComplementInfinitesimal_statement n d R' X'.toSubmodule
      (fun c _ hv => X'.apply_mem_toSubmodule c hv) hX' i.val i.property ζ hR' z
    obtain ⟨v, hv⟩ := exists_ne (0 : V₀)
    have hcc : c = c' := smul_left_injective ℂ hv (LinearMap.congr_fun (hc.symm.trans hc') v)
    exact ⟨c, hF, hF'.trans (congrArg (fun s : ℂ => s • (1 : Module.End ℂ X'.toSubmodule)) hcc.symm)⟩
  obtain ⟨e, he⟩ := productLie_equiv_of_place_characters ξ ψ
    (isIrreducibleLie_harrisMatrixComplement n d R X hX hA)
    (isIrreducibleLie_harrisMatrixComplement n d R' X' hX' hA') hχ
  exact ⟨e, harrisMatrixComplementGroupIntertwining_statement n d R X hX R' X' hX' e.toLinearMap he⟩

end Langlands.Shimura.KottwitzReal
