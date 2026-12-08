import Langlands.Representation.RealReductive.Bridge.HarrisMatrixCompactHighestWeight
import Langlands.Representation.Archimedean.UpperVermaCharacter
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Shimura.PEL.HarrisKottwitzMatrixAtomDifferential

/-! # The highest weight line of the compact-complement atom -/

noncomputable section

open Module Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Archimedean.SpecialLinearWeights (map_lie_eq)
open Langlands.Automorphic.ComplexPlaceParameter
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.FiniteVectors
open scoped BigOperators Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "eij" => fun p q : Fin n => Matrix.single p q (1 : ℂ)

private theorem upper_weight_antitone {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ξ : Mat →ₗ⁅ℂ⁆ Module.End ℂ V) {v : V} (hv : v ≠ 0)
    {ν : Fin n → ℂ} (hup : ∀ p q, p < q → ξ (eij p q) v = 0)
    (hdiag : ∀ p, ξ (eij p p) v = ν p • v) : Antitone (fun p => (ν p).re) := by
  intro p q hpq
  rcases lt_or_eq_of_le hpq with h | rfl
  · let D := eij p p - eij q q
    have h₁ : ⁅eij p q, eij q p⁆ = D := by
      simp [D, LieRing.of_associative_ring_bracket]
    have h₂ : ⁅D, eij p q⁆ = (2 : ℂ) • eij p q := by
      simp [D, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
        h.ne.symm, two_smul]
    have h₃ : ⁅D, eij q p⁆ = -((2 : ℂ) • eij q p) := by
      simp [D, LieRing.of_associative_ring_bracket, add_mul, mul_add,
        h.ne, two_smul, sub_eq_add_neg]
    have H₁ : ξ (eij p q) * ξ (eij q p) - ξ (eij q p) * ξ (eij p q) = ξ D := by
      rw [map_lie_eq, h₁]
    have H₂ : ξ D * ξ (eij p q) - ξ (eij p q) * ξ D = 2 • ξ (eij p q) := by
      rw [map_lie_eq, h₂, map_smul, two_smul, two_nsmul]
    have H₃ : ξ D * ξ (eij q p) - ξ (eij q p) * ξ D = -(2 • ξ (eij q p)) := by
      rw [map_lie_eq, h₃, map_neg, map_smul, two_smul, two_nsmul]
    have hD : ξ D v = (ν p - ν q) • v := by
      rw [show D = eij p p - eij q q from rfl, map_sub, LinearMap.sub_apply, hdiag, hdiag, sub_smul]
    obtain ⟨k, hk⟩ := (GLReynolds.sl2_nat H₁ H₂ H₃ hv hD (hup p q h)).1
    have hre := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rfl

private theorem upper_character_at_vector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : Mat →ₗ⁅ℂ⁆ Module.End ℂ V) {v : V} (hv : v ≠ 0) {ν : Fin n → ℂ}
    (hup : ∀ p q, p < q → ξ (eij p q) v = 0)
    (hdiag : ∀ p, ξ (eij p p) v = ν p • v)
    (z : VermaGL.center n) {s : ℂ} (hs : UniversalEnvelopingAlgebra.lift ℂ ξ z = s • 1) :
    VermaShifted.upperCharacter n ν z = s := by
  have h := VermaShifted.upperCharacter_action n ν (UniversalEnvelopingAlgebra.lift ℂ ξ) v
    (fun p q hpq => by
      simpa only [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply] using (hup p q hpq))
    (fun p => by
      simpa only [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply] using (hdiag p)) z
  rw [hs, LinearMap.smul_apply, Module.End.one_apply] at h
  exact (smul_left_injective ℂ hv h).symm

private theorem upper_weight_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξ : Mat →ₗ⁅ℂ⁆ Module.End ℂ V) (η : Mat →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hchar : HasCommonInfinitesimalCharacter ξ η)
    {v : V} (hv : v ≠ 0) {w : W} (hw : w ≠ 0) {ν μ : Fin n → ℂ}
    (hvup : ∀ p q, p < q → ξ (eij p q) v = 0)
    (hwup : ∀ p q, p < q → η (eij p q) w = 0)
    (hvdiag : ∀ p, ξ (eij p p) v = ν p • v)
    (hwdiag : ∀ p, η (eij p p) w = μ p • w) : ν = μ := by
  have h : VermaShifted.upperCharacter n ν = VermaShifted.upperCharacter n μ := by
    ext z
    obtain ⟨s, hsξ, hsη⟩ := hchar z
    exact (upper_character_at_vector ξ hv hvup hvdiag z hsξ).trans
      (upper_character_at_vector η hw hwup hwdiag z hsη).symm
  have sorted (f : Fin n → ℂ) (hf : Antitone (fun p => (f p).re)) :
      (List.ofFn fun p => f p + rho n p).Pairwise (fun a b => b.re < a.re) := by
    apply List.pairwise_ofFn.mpr
    intro p q hpq
    simp only [Complex.add_re]
    apply add_lt_add_of_le_of_lt (hf hpq.le)
    have hρ : rho n p - rho n q = (q.val : ℂ) - p.val := by unfold rho; ring
    have hre := congrArg Complex.re hρ
    simp only [Complex.sub_re, Complex.natCast_re] at hre
    have hlt : (p.val : ℝ) < q.val := by exact_mod_cast hpq
    linarith
  let _ : Std.Antisymm (fun a b : ℂ => b.re < a.re) :=
    ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  have hperm := (VermaShifted.upperCharacter_eq_iff n ν μ).mp h
  have hlist := List.Perm.eq_of_pairwise' (sorted ν (upper_weight_antitone ξ hv hvup hvdiag))
    (sorted μ (upper_weight_antitone η hw hwup hwdiag)) hperm
  exact funext fun p => add_right_cancel (congrFun (List.ofFn_injective hlist) p)

variable {I : Type u} [DecidableEq I] (d : I)

local notation "Ic" => {i : I // i ≠ d}
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "E" => harrisRootVector (n := n) (I := I)
local notation "revM" => Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))
local notation "resL" => harrisMatrixComplementLieRestriction n d

private theorem placeLie_single (i : I) (p q : Fin n) :
    harrisMatrixPlaceLie n I i (eij p q) = E i (Fin.rev p) (Fin.rev q) := by
  have h : revM (eij p q) = eij (Fin.rev p) (Fin.rev q) := by
    ext a b
    change eij p q (Fin.rev a) (Fin.rev b) = eij (Fin.rev p) (Fin.rev q) a b
    simp only [Matrix.single_apply, Fin.rev_eq_iff]
  change HarrisUnitaryLieAlgebra.mk (Pi.single i (revM (eij p q))) = _
  rw [h]
  rfl

private theorem restriction_root (i : Ic) (p q : Fin n) :
    resL (E i.val (Fin.rev p) (Fin.rev q)) = unit ℂ (fun _ : Ic => n) i p q := by
  funext j
  rw [harrisMatrixComplementLieRestriction_apply]
  change revM ((Pi.single i.val (eij (Fin.rev p) (Fin.rev q)) : I → Mat) j.val) =
    (Pi.single i (eij p q) : Ic → Mat) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
    ext a b
    change eij (Fin.rev p) (Fin.rev q) (Fin.rev a) (Fin.rev b) = eij p q a b
    simp only [Matrix.single_apply, Fin.rev_inj]
  · rw [Pi.single_eq_of_ne (fun he => h (Subtype.ext he)), Pi.single_eq_of_ne h, map_zero]

variable {m : ℕ}

/-- In the order of increasing original matrix indices, these are the
highest weight equations on the compact-complement coordinates. -/
def IsHarrisMatrixAtomHighestWeight (δ : L →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ)
    (wt : Ic → Fin n → ℂ) (z : Fin m → ℂ) : Prop :=
  (∀ (i : Ic) (p q : Fin n), q < p → δ (E i.val p q) *ᵥ z = 0) ∧
    ∀ (i : Ic) (p : Fin n), δ (E i.val p p) *ᵥ z = wt i p • z

variable [Fintype I]
  (R : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R.action))
  [FiniteDimensional ℂ X.toSubmodule]
  (hX : X.toSubmodule ≤
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule)

local notation "F" => ↥X.toSubmodule
local notation "b" => stdOrthonormalBasis ℂ F
local notation "k" => Module.finrank ℂ F
local notation "ξX" => harrisMatrixComplementLieAction n d R X hX
local notation "dτ" => harrisMatrixAtomDifferential n d R X hX
local notation "B" => (b).toBasis.equivFun
local notation "Hw" => IsHarrisMatrixAtomHighestWeight d dτ

private theorem differential_mulVec (Y : L) (x : F) :
    dτ Y *ᵥ B x = B (ξX (resL Y) x) :=
  LinearMap.toMatrix_mulVec_repr (b).toBasis (b).toBasis _ _

private theorem atom_upper_units_iff (wt : Ic → Fin n → ℂ) (x : F) :
    Hw wt (B x) ↔
      (∀ (i : Ic) (p q : Fin n), p < q → ξX (unit ℂ (fun _ : Ic => n) i p q) x = 0) ∧
      ∀ (i : Ic) (p : Fin n), ξX (unit ℂ (fun _ : Ic => n) i p p) x = wt i (Fin.rev p) • x := by
  constructor
  · intro hx
    constructor
    · intro i p q hpq
      apply (B).injective
      rw [← restriction_root d i p q, ← differential_mulVec, hx.1 i _ _ (Fin.rev_lt_rev.mpr hpq),
        map_zero]
    · intro i p
      apply (B).injective
      rw [← restriction_root d i p p, ← differential_mulVec, hx.2, map_smul]
  · intro hx
    constructor
    · intro i p q hpq
      rw [← Fin.rev_rev p, ← Fin.rev_rev q, differential_mulVec, restriction_root,
        hx.1 i _ _ (Fin.rev_lt_rev.mpr hpq), map_zero]
    · intro i p
      rw [← Fin.rev_rev p, differential_mulVec, restriction_root, hx.2, map_smul]

omit [Fintype I] in
private theorem complement_unit_entry (i j : Ic) (p q r s : Fin n) :
    unit ℂ (fun _ : Ic => n) i p q j r s = if j = i ∧ r = p ∧ s = q then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    rw [unit, Pi.single_eq_same, Matrix.single_apply]
    simp [eq_comm]
  · simp [unit, hj]

/-- In the order of increasing original matrix indices, a compact-complement atom has
a highest weight whose space is spanned by one nonzero coordinate vector. -/
theorem exists_harrisMatrixAtomHighestWeight_line (hA : IsAtom X) :
    ∃ (wt : Ic → Fin n → ℂ) (z : Fin k → ℂ), z ≠ 0 ∧ Hw wt z ∧
      ∀ y, Hw wt y → ∃ t : ℂ, t • z = y := by
  classical
  have hirr := isIrreducibleLie_harrisMatrixComplement n d R X hX hA
  let _ : Nontrivial F := hirr.1
  obtain ⟨x, νx, hx, _⟩ := exists_productHighestWeight ξX
  let wt (i : Ic) (p : Fin n) := νx i (Fin.rev p)
  let c (_ : Ic) (p : Fin n) : ℝ := -(p.val : ℝ)
  have hc (i : Ic) : StrictAnti (c i) := by
    intro p q hpq
    exact neg_lt_neg (by exact_mod_cast hpq)
  have he := (productDiagonalGrading_eigenspaces ξX hirr (fun i => (hc i).injective)
    (hx.for_grading hc)).1
  refine ⟨wt, B x, fun hz => hx.1 ((B).injective (hz.trans (map_zero B).symm)), ?_, ?_⟩
  · apply (atom_upper_units_iff d R X hX wt x).mpr
    constructor
    · intro i p q hpq
      apply hx.2.1
      intro j r s hrs
      have htest : ¬ (j = i ∧ r = p ∧ s = q) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact (not_le_of_gt hpq) hrs
      simp [complement_unit_entry, htest]
    · intro i p
      have h := hx.2.2 (unit ℂ (fun _ : Ic => n) i p p) fun j r s hrs => by
        have htest : ¬ (j = i ∧ r = p ∧ s = p) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hrs rfl
        simp [complement_unit_entry, htest]
      simpa only [complement_unit_entry, and_self, mul_ite, mul_one, mul_zero, ite_and,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, wt, Fin.rev_rev] using h
  · intro y hy
    let v := (B).symm y
    have hv := (atom_upper_units_iff d R X hX wt v).mp
      (show Hw wt (B v) from by simpa only [v, LinearEquiv.apply_symm_apply] using hy)
    have hm : v ∈ (ξX (productDiagonalGrading c)).eigenspace
        (∑ i, ∑ p, νx i p * (c i p : ℂ)) := by
      apply Module.End.mem_eigenspace_iff.mpr
      conv_lhs => rw [← (glBasis ℂ (fun _ : Ic => n)).sum_repr (productDiagonalGrading c)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, glBasis_repr,
        glBasis_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [hv.2, smul_smul, mul_comm]
        simp [productDiagonalGrading, wt]
      · intro q _ hq
        rw [show productDiagonalGrading c i p q = 0 from Matrix.diagonal_apply_ne _ hq.symm,
          zero_smul]
      · simp
    change (ξX (productDiagonalGrading c)).eigenspace
      (∑ i, ∑ p, νx i p * (c i p : ℂ)) = Submodule.span ℂ {x} at he
    rw [he] at hm
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨t, by simpa only [v, map_smul, LinearEquiv.apply_symm_apply] using congrArg B ht⟩

/-- In the same compact positive order, the highest weight of the atom is the
restriction of the coefficient's highest weight to the compact places. -/
theorem harrisMatrixAtomHighestWeight_eq_coefficient
    {V : Type a} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (hchar : HasCommonInfinitesimalCharacter ξ R.lie)
    {c : I → Fin n → ℝ} (hc : ∀ i : Ic, StrictMono (c i.val))
    {ν : I → Fin n → ℂ} {v : V} (hv : IsProductHighestWeightVectorFor ξ c ν v)
    {wt : Ic → Fin n → ℂ} {z : Fin k → ℂ} (hz : z ≠ 0) (hw : Hw wt z) (i : Ic) :
    wt i = ν i.val := by
  classical
  let x := (B).symm z
  have hx : x ≠ 0 := fun h => hz ((B).symm.injective (h.trans (map_zero (B).symm).symm))
  have hxu := (atom_upper_units_iff d R X hX wt x).mp
    (show Hw wt (B x) from by simpa only [x, LinearEquiv.apply_symm_apply] using hw)
  let ξi := ξ.comp (harrisMatrixPlaceLie n I i.val)
  let ηi := harrisMatrixCompactPlaceLieAction n d R X.toSubmodule
    (fun g _ hg => X.apply_mem_toSubmodule g hg) hX i.val i.property
  have hi : HasCommonInfinitesimalCharacter ξi ηi :=
    harrisMatrixComplementInfinitesimal_statement n d R X.toSubmodule
      (fun g _ hg => X.apply_mem_toSubmodule g hg) hX i.val i.property ξ hchar
  have hη (p q : Fin n) : ηi (eij p q) = ξX (unit ℂ (fun _ : Ic => n) i p q) :=
    (harrisMatrixComplementLieAction_single n d R X hX i (eij p q)).symm
  have hξ (p q : Fin n) : ξi (eij p q) = ξ (E i.val (Fin.rev p) (Fin.rev q)) := by
    change ξ (harrisMatrixPlaceLie n I i.val (eij p q)) = _
    rw [placeLie_single]
  have hEq : (fun p => wt i (Fin.rev p)) = fun p => ν i.val (Fin.rev p) := by
    refine upper_weight_eq ηi ξi (fun s => by
      obtain ⟨t, ht₁, ht₂⟩ := hi s
      exact ⟨t, ht₂, ht₁⟩) hx hv.1 ?_ ?_ ?_ ?_
    · intro p q hpq
      rw [hη, hxu.1 i p q hpq]
    · intro p q hpq
      rw [hξ]
      apply hv.2.1
      intro j r s hrs
      have htest : ¬ (j = i.val ∧ r = Fin.rev p ∧ s = Fin.rev q) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact (not_le_of_gt (hc i (Fin.rev_lt_rev.mpr hpq))) hrs
      change (E i.val (Fin.rev p) (Fin.rev q)).matrices j r s = 0
      simp [harrisRootVector_entry, htest]
    · intro p
      rw [hη, hxu.2]
    · intro p
      rw [hξ]
      have h := hv.2.2 (E i.val (Fin.rev p) (Fin.rev p)) fun j r s hrs => by
        have htest : ¬ (j = i.val ∧ r = Fin.rev p ∧ s = Fin.rev p) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hrs rfl
        change (E i.val (Fin.rev p) (Fin.rev p)).matrices j r s = 0
        simp [harrisRootVector_entry, htest]
      change ξ (E i.val (Fin.rev p) (Fin.rev p)) v =
        (∑ j, ∑ q, ν j q * (E i.val (Fin.rev p) (Fin.rev p)).matrices j q q) • v at h
      simpa only [harrisRootVector_entry, and_self, mul_ite, mul_one, mul_zero, ite_and,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using h
  funext p
  simpa only [Fin.rev_rev] using congrFun hEq (Fin.rev p)

end Langlands.RealReductive.Bridge
