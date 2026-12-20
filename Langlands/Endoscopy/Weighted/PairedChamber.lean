import Langlands.Endoscopy.Weighted.CorootRays

/-! # Transporting a stable chamber and a face across paired Levi inclusions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule InducedDiagramProof
open Langlands.GroupScheme.SplitExistence

variable {A B D : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M H : LeviPair ρ}

/-- Two chambers with the same positive direction and the same face test in
the common rational space. -/
structure PairedChamber (M H : LeviPair ρ) where
  left : CorootChamber ρ.first M.first H.first
  right : CorootChamber ρ.second M.second H.second
  p : B.YQ →ₗ[ℚ] ℚ
  pos₁ : ∀ i : left.simple, 0 < p (left.vectors ψ.push i)
  pos₂ : ∀ j : right.simple, 0 < p (ratMap B.Y (right.vec j))
  q : B.YQ →ₗ[ℚ] ℚ
  face₁ : ∀ i : left.simple, i.val.val ∈ M.first ↔ q (left.vectors ψ.push i) = 0
  face₂ : ∀ j : right.simple, j.val.val ∈ M.second ↔ q (ratMap B.Y (right.vec j)) = 0

namespace PairedChamber

private def extend (f : D.Y →ₗ[ℤ] ℤ) : D.YQ →ₗ[ℚ] ℚ :=
  ((Algebra.linearMap ℤ ℚ).comp f).liftBaseChange ℚ

private theorem extend_eval (f : D.Y →ₗ[ℤ] ℤ) (x : D.Y) :
    extend (D := D) f (ratMap D.Y x) = (f x : ℚ) := by
  exact one_smul ℚ (f x : ℚ)

private theorem clear (f : D.YQ →ₗ[ℚ] ℚ) :
    ∃ (g : D.Y →ₗ[ℤ] ℤ) (c : ℚ), 0 < c ∧ ∀ y, (g y : ℚ) = c * f (ratMap D.Y y) := by
  let b := Module.Free.chooseBasis ℤ D.Y
  let F := (f.restrictScalars ℤ).comp (ratMap D.Y)
  obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i => F (b i))
  have hn' : (n.val : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp n.property)
  choose a ha using fun i => (show ∃ a : ℤ, algebraMap ℤ ℚ a = n.val • F (b i) from hn i)
  let g := b.constr ℤ a
  have hg : (Algebra.linearMap ℤ ℚ).comp g = n.val • F := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, show g (b i) = a i from b.constr_basis ℤ a i]
    exact ha i
  refine ⟨n.val • g, (n.val : ℚ) ^ 2, sq_pos_of_ne_zero hn', fun y => ?_⟩
  have hy : (g y : ℚ) = n.val • f (ratMap D.Y y) := DFunLike.congr_fun hg y
  rw [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hy, zsmul_eq_mul, sq, mul_assoc]

private def v (D : BasedDatum) (i : D.I) := ratMap D.Y (D.datum.coroot i)

omit [Finite Γ] in
theorem levi_closed {τ : Γ →* D.datum.Aut} {R : Set D.I} (hr : IsLevi D τ R) :
    IsClosedStable τ R := by
  refine ⟨?_, levi_stable (RootInduction.trivial hr)⟩
  obtain ⟨y, hy⟩ := hr.1
  rw [hy]
  intro i hi j hj
  change D.datum.toLinearMap (D.datum.root i) y = 0 at hi
  change D.datum.toLinearMap (D.datum.root (D.datum.reflectionPerm i j)) y = 0
  rw [D.datum.root_reflectionPerm, D.datum.reflection_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, hi, smul_zero, sub_zero]
  exact hj

private theorem line_test (N : LeviPair ρ) (j : B.I) :
    j ∈ N.second ↔ ℚ ∙ v B j ∈ (fun x => ℚ ∙ ψ.push x) '' A.coroots N.first := by
  rw [N.coroots]
  refine ⟨fun h => ⟨_, ⟨j, h, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
  change ℚ ∙ v B k = ℚ ∙ v B j at he
  obtain ⟨y, hy⟩ := N.levi₂.1
  let := Fintype.ofFinite B.I
  let f := B.datum.flip.toLinearMap y
  let q := extend (D := B) (f.comp B.datum.flip.Polarization)
  have hz (i : B.I) : i ∈ N.second ↔ q (v B i) = 0 := by
    have h := two_mul_dual_polarization_root B.datum.flip f i
    have h4 := four_le_rootForm_root B.datum.flip i
    have hp : B.datum.flip.RootForm (B.datum.flip.root i) (B.datum.flip.root i) ≠ 0 := by omega
    rw [hy, Set.mem_ofPred_eq, show q (v B i) = _ from extend_eval (D := B) _ _,
      Int.cast_eq_zero, LinearMap.comp_apply]
    change f (B.datum.flip.coroot i) = 0 ↔ f (B.datum.flip.Polarization (B.datum.flip.root i)) = 0
    rw [← mul_eq_zero_iff_left (show (2 : ℤ) ≠ 0 by decide) (b := f (B.datum.flip.Polarization
      (B.datum.flip.root i))), h, mul_eq_zero_iff_left hp]
  have ht : ℚ ∙ v B j ≤ LinearMap.ker q := by
    rw [← he, span_singleton_le_iff_mem]
    exact (hz k).mp hk
  exact (hz j).mpr (ht (mem_span_singleton_self _))

private theorem ray (N : LeviPair ρ) (j : B.I) (hj : j ∈ N.second) :
    ∃ (i : A.I) (c : ℚ), i ∈ N.first ∧ 0 < c ∧ c • ψ.push (v A i) = v B j := by
  obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := (line_test N j).mp hj
  change ℚ ∙ ψ.push (v A i) = ℚ ∙ v B j at he
  obtain ⟨c, hc⟩ := span_singleton_eq_span_singleton.mp he
  change (c : ℚ) • ψ.push (v A i) = v B j at hc
  rcases c.ne_zero.lt_or_gt with h|h
  · refine ⟨A.datum.reflectionPerm i i, -c.val, (levi_closed N.levi₁).reflect i hi i hi,
      neg_pos.mpr h, ?_⟩
    unfold v at *
    rw [A.datum.coroot_reflectionPerm, A.datum.coreflection_apply_self, map_neg, map_neg,
      neg_smul, smul_neg, neg_neg, hc]
  · exact ⟨i, c, hi, h, hc⟩

private theorem act (a : D.datum.Aut) (i : D.I) :
    a.coweightEquiv.symm.baseChange ℤ ℚ _ _ (v D i) = v D (a.indexEquiv i) := by
  have h : a.coweightEquiv.symm (D.datum.coroot i) = D.datum.coroot (a.indexEquiv i) := by
    rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  exact congrArg (ratMap D.Y) h

/-- Transport the two forms of the first chamber by the inverse rational
isogeny and clear denominators independently. -/
theorem of_left (C : CorootChamber ρ.first M.first H.first) (h₂ : M.second ⊆ H.second) :
    Nonempty (PairedChamber M H) := by
  let p := (extend (D := A) C.f).comp ψ.push.symm.toLinearMap
  let q := (extend (D := A) C.p).comp ψ.push.symm.toLinearMap
  have hp (i : A.I) : p (ψ.push (v A i)) = (C.f (A.datum.coroot i) : ℚ) := by
    change extend (D := A) C.f (ψ.push.symm (ψ.push _)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact extend_eval (D := A) _ _
  have hq (i : A.I) : q (ψ.push (v A i)) = (C.p (A.datum.coroot i) : ℚ) := by
    change extend (D := A) C.p (ψ.push.symm (ψ.push _)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact extend_eval (D := A) _ _
  have hf (j : B.I) (hj : j ∈ H.second) : j ∈ M.second ↔ q (v B j) = 0 := by
    constructor
    · intro hm
      obtain ⟨i, c, hi, _, he⟩ := ray M j hm
      rw [← he, map_smul, hq, (C.face i (C.subset hi)).mp hi, Int.cast_zero, smul_zero]
    · intro hz
      obtain ⟨i, c, hi, hc, he⟩ := ray H j hj
      rw [← he, map_smul, smul_eq_mul, hq, mul_eq_zero_iff_left hc.ne', Int.cast_eq_zero] at hz
      apply (line_test M j).mpr
      rw [← he, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc.ne')]
      exact ⟨_, ⟨i, (C.face i hi).mpr hz, rfl⟩, rfl⟩
  obtain ⟨f, a, ha, hfa⟩ := clear (D := B) p
  obtain ⟨g, b, hb, hgb⟩ := clear (D := B) q
  have hpos (j : B.I) : 0 < f (B.datum.coroot j) ↔ 0 < p (v B j) := by
    rw [← Int.cast_pos (R := ℚ), hfa, mul_pos_iff_of_pos_left ha]
    rfl
  have hreg (j : B.I) (hj : j ∈ H.second) : f (B.datum.coroot j) ≠ 0 := by
    obtain ⟨i, c, hi, hc, he⟩ := ray H j hj
    rw [← Int.cast_ne_zero (α := ℚ), hfa]
    change a * p (v B j) ≠ 0
    rw [← he, map_smul, smul_eq_mul, hp]
    exact mul_ne_zero ha.ne' (mul_ne_zero hc.ne' (Int.cast_ne_zero.mpr (C.regular i hi)))
  have hstable (s : Γ) (j : B.I) (hj : j ∈ H.second) :
      0 < f (B.datum.coroot ((ρ.second s).indexEquiv j)) ↔ 0 < f (B.datum.coroot j) := by
    obtain ⟨i, c, hi, hc, he⟩ := ray H j hj
    rw [hpos, hpos, ← act (ρ.second s) j, ← he, map_smul, (ρ.compat s).2.2.2,
      act (ρ.first s) i, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc, hp, hp, Int.cast_pos, Int.cast_pos]
    exact C.positive s i hi
  have hnn (j : B.I) (hj : j ∈ H.second) (h : 0 < f (B.datum.coroot j)) :
      0 ≤ g (B.datum.coroot j) := by
    obtain ⟨i, c, hi, hc, he⟩ := ray H j hj
    rw [hpos, ← he, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hc, hp, Int.cast_pos] at h
    rw [← Int.cast_nonneg_iff (R := ℚ), hgb]
    change 0 ≤ b * q (v B j)
    rw [← he, map_smul, smul_eq_mul, hq]
    exact mul_nonneg hb.le (mul_nonneg hc.le (Int.cast_nonneg (C.nonneg i hi h)))
  have hface (j : B.I) (hj : j ∈ H.second) : j ∈ M.second ↔ g (B.datum.coroot j) = 0 := by
    rw [hf j hj, ← Int.cast_eq_zero (α := ℚ), hgb, mul_eq_zero_iff_left hb.ne']
    rfl
  let T : CorootChamber ρ.second M.second H.second :=
    ⟨levi_closed H.levi₂, h₂, f, hreg, hstable, g, hnn, hface⟩
  refine ⟨⟨C, T, p, ?_, fun j => (hpos _).mp j.property.1, q, ?_,
    fun j => hf _ j.val.property⟩⟩
  · intro i
    change 0 < p (ψ.push (v A i.val.val))
    rw [hp, Int.cast_pos]
    exact i.property.1
  · intro i
    change i.val.val ∈ M.first ↔ q (ψ.push (v A i.val.val)) = 0
    rw [hq, Int.cast_eq_zero]
    exact C.face _ i.val.property

end PairedChamber
end Langlands.Endoscopy.Weighted
