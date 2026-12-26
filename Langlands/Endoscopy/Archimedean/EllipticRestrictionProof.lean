import Langlands.Endoscopy.Archimedean.EllipticRestriction
import Langlands.Endoscopy.Archimedean.EllipticFibresProof

/-! # Recovering the split character from a periodic action -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

private theorem trivial_of_periodic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (n : ℕ) (hn : 0 < n) (hA : ∀ x, A^[n] x = x)
    (χ : E → ℂ) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hi : ∀ x, χ (A x) = χ x) (ht : ∀ x, A x = x → χ x = 1) (y : E) : χ y = 1 := by
  let x := (n : ℝ)⁻¹ • y
  let f (i : ℕ) := A^[i] x
  have hstep (i : ℕ) : f (i + 1) = A (f i) := Function.iterate_succ_apply' _ _ _
  have hf (i : ℕ) : χ (f i) = χ x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hstep, hi, ih]
  have hsum (m : ℕ) : χ (∑ i ∈ Finset.range m, f i) = χ (m • x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, succ_nsmul, hadd, hadd, ih, hf]
  have hfix : A (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, f i := by
    rw [map_sum]
    have h := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ, show f n = f 0 from hA x] at h
    simp only [hstep] at h
    exact (add_right_cancel h).symm
  rw [← show n • x = y by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ (by exact_mod_cast hn.ne') y,
    ← hsum]
  exact ht _ hfix

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R} {X : Type v}
  {B : TwistedSpace G X} {ω : G →* ℂ} {σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup}
  {p q : EllipticZero.{u,v,w,d} P₀ B ω} {ν μ : P.ComplexDual} {A : Module.End ℝ P.splitPart}

namespace NormalizerLift.OverZeroLevi

private theorem split_eqs (hp : p.val.OverZeroLevi P σ A ν) (Y : P.splitPart) :
    Complex.exp (ν (A Y)) = ω (P.splitPartExp Y) * Complex.exp (ν Y) ∧
    (A Y = Y → Complex.exp (ν Y) = 1) := by
  obtain ⟨h, hr, ha, he, _⟩ := hp
  let i := Subgroup.inclusion h.le
  have he' (Z : P.splitPart) (x) :
      p.val.rep.action (i (P.splitPartExp Z)) x = Complex.exp (ν Z) • x := he Z x
  have : Nontrivial p.val.rep.Space := p.property.1.inducing.2.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : p.val.rep.Space)
  constructor
  · have e := p.val.intertwines (i (P.splitPartExp Y)) (i (P.splitPartExp (A Y))) (ha Y) x
    rw [he', he', map_smul, ← mul_smul] at e
    exact smul_left_injective ℂ (show p.val.op x ≠ 0 by simpa using hx) e
  · intro hy
    have hz : (P.splitPartExp Y : G) ∈ (fixedSplit R B : Set G) := by
      rw [← hr]
      exact ⟨⟨Y, rfl⟩, by rw [ha, hy]⟩
    have e := p.property.2.2 (i (P.splitPartExp Y)) hz x
    rw [he'] at e
    exact smul_left_injective ℂ hx (e.trans (one_smul _ x).symm)

theorem character_eq (hp : p.val.OverZeroLevi P σ A ν) (hq : q.val.OverZeroLevi P σ A μ)
    (hA : ∃ n : ℕ, 0 < n ∧ ∀ Y, A^[n] Y = Y) (Y : P.splitPart) :
    Complex.exp (ν Y) = Complex.exp (μ Y) := by
  obtain ⟨n, hn, he⟩ := hA
  apply (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp
  refine trivial_of_periodic A n hn he (fun Z => Complex.exp (ν Z) / Complex.exp (μ Z))
    ?_ ?_ ?_ Y
  · intro x y
    rw [map_add, map_add, Complex.exp_add, Complex.exp_add, div_mul_div_comm]
  · intro x
    rw [(hp.split_eqs x).1, (hq.split_eqs x).1, mul_div_mul_left _ _
      (isUnit_iff_ne_zero.mp ((Group.isUnit _).map ω))]
  · intro x hx
    rw [(hp.split_eqs x).2 hx, (hq.split_eqs x).2 hx, div_one]

private theorem full_action (hp : p.val.OverZeroLevi P σ A ν) :
    ∃ (h : P.leviSubgroup = p.val.levi) (U : p.val.rep.Space ≃ₗᵢ[ℂ] σ.Space),
      ∀ (a : P.leviSubgroup) x, U ((p.val.onLevi P h).action a x) =
        σ.action (P.zeroLeviPart a) (Complex.exp (ν (P.splitCoord a)) • U x) := by
  obtain ⟨h, _, _, he, U, hu⟩ := hp
  refine ⟨h, U, fun a x => ?_⟩
  let i : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ hm => hm.1
  have decomp : i (P.zeroLeviPart a) * P.splitPartExp (P.splitCoord a) = a :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp a)
  have eq := congrArg (fun b => U ((p.val.onLevi P h).action b x)) decomp
  have hm (y) : U ((p.val.onLevi P h).action (i (P.zeroLeviPart a)) y) =
      σ.action (P.zeroLeviPart a) (U y) := hu _ _
  simp only [map_mul, mul_apply_eq_comp, hm, he, map_smul] at eq
  rw [map_smul]
  exact eq.symm

theorem sameInducing (hp : p.val.OverZeroLevi P σ A ν) (hq : q.val.OverZeroLevi P σ A μ)
    (hA : ∃ n : ℕ, 0 < n ∧ ∀ Y, A^[n] Y = Y) : p.val.SameInducing q.val := by
  have hc := hp.character_eq hq hA
  obtain ⟨h, U, hu⟩ := hp.full_action
  obtain ⟨k, V, hv⟩ := hq.full_action
  refine ⟨1, MulEquiv.subgroupCongr (h.symm.trans k), U.trans V.symm, ?_, ?_⟩
  · intro a
    rw [one_mul, mul_one]
    rfl
  · intro a x
    let b : P.leviSubgroup := ⟨a, h.symm.le a.property⟩
    change V.symm (U ((p.val.onLevi P h).action b x)) =
      (q.val.onLevi P k).action b (V.symm (U x))
    apply V.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hu, hv,
      LinearIsometryEquiv.apply_symm_apply, hc]

end NormalizerLift.OverZeroLevi

theorem ellipticRestriction : EllipticRestrictionStatement.{u,v,w,d,k} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ P X B ω hw σ Θ hf hΘ
  refine ⟨fun A ha _ _ _ _ hp hq => hp.character_eq hq (hΘ A ha), ?_⟩
  intro I s
  let F (A : Module.End ℝ P.splitPart) := {i | ∃ ν, (s.rep i).val.OverZeroLevi P σ A ν}
  have fin (A) (ha : A ∈ Θ) : (F A).Finite := by
    rcases (F A).eq_empty_or_nonempty with h | ⟨i, ν, hi⟩
    · rw [h]
      exact Set.finite_empty
    apply (ellipticFibres P₀ B ω hw s (s.rep i)).2.2.subset
    rintro j ⟨μ,hj⟩
    exact hi.sameInducing hj (hΘ A ha)
  exact (hf.biUnion fin).subset fun i ⟨A, ha, hi⟩ => Set.mem_biUnion ha hi

end Langlands.Endoscopy.Archimedean
