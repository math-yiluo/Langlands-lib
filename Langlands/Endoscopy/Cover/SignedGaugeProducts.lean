import Langlands.Endoscopy.Cover.TitsSystem
import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof
import Langlands.GroupScheme.Absolute.CocharacterAveraging

/-! # Gauge products on a signed set with equivariant labels -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open TransferFactor.ChiCochainCoboundary
open scoped Classical

universe u v

namespace AdmissibleSet

theorem gauge_nonempty {Γ : Type u} [Group Γ] {R : Type v} [Finite R]
    (D : AdmissibleSet Γ R) : Nonempty D.Gauge := by
  let := Fintype.ofFinite R
  let e := Fintype.equivFin R
  refine ⟨⟨{a | e a < e (D.neg a)}, ?_⟩⟩
  intro a
  change e (D.neg a) < e (D.neg (D.neg a)) ↔ ¬ e a < e (D.neg a)
  rw [D.invol, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (e.injective.ne (D.free a)))

end AdmissibleSet

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

def analyticSign (a : R) : AnalyticDual (torusAction F K T) :=
  (AnalyticDual.character _).symm (D.labelSign a)

theorem analyticSign_neg (a : R) : D.analyticSign (D.neg a) = D.analyticSign a := by
  rw [analyticSign, analyticSign, labelSign, labelSign, D.negative, TransferFactor.ChiCochainCoboundary.sign_neg]

theorem analyticSign_pow_mod (a : R) (n : ℕ) :
    D.analyticSign a ^ n = D.analyticSign a ^ (n % 2) := by
  unfold analyticSign labelSign
  rw [← map_pow, ← map_pow]
  exact congrArg _ (sign_pow_mod _ _ n)

theorem smul_analyticSign (s : K ≃ₐ[F] K) (a : R) :
    s • D.analyticSign a = D.analyticSign (D.act s a) := by
  apply (AnalyticDual.character _).injective
  apply MonoidHom.ext
  intro m
  change D.labelSign a (.ofAdd (cocharacterLattice.galoisRepresentation F K T s⁻¹ m.toAdd)) =
    D.labelSign (D.act s a) m
  simp only [labelSign, tensorPoint_apply, toAdd_ofAdd,
    latticePairing_galoisRepresentation_right, inv_inv, D.galois]

local notation "allR" => Set.Finite.toFinset (Set.finite_univ : Set.Finite (Set.univ : Set R))

/-- Product of the label signs with multiplicities indexed by the signed set. -/
def signProduct (e : R → ℕ) : AnalyticDual (torusAction F K T) :=
  ∏ a ∈ allR, D.analyticSign a ^ e a

theorem signProduct_filter (f : R → Prop) [DecidablePred f] :
    (AnalyticDual.character (torusAction F K T)).symm
      (∏ a ∈ allR with f a, D.labelSign a) = D.signProduct (fun a => ind (f a)) := by
  rw [signProduct, map_prod, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro a _
  by_cases h : f a <;> simp [ind, h, analyticSign]

theorem signProduct_mul (e e' : R → ℕ) :
    D.signProduct e * D.signProduct e' = D.signProduct (fun a => e a + e' a) := by
  simp only [signProduct, ← Finset.prod_mul_distrib, pow_add]

theorem signProduct_inv (e : R → ℕ) : (D.signProduct e)⁻¹ = D.signProduct e := by
  apply inv_eq_of_mul_eq_one_right
  rw [D.signProduct_mul]
  apply Finset.prod_eq_one
  intro a _
  rw [D.analyticSign_pow_mod]
  rw [show (e a + e a) % 2 = 0 by omega, pow_zero]

theorem smul_signProduct (s : K ≃ₐ[F] K) (e : R → ℕ) :
    s • D.signProduct e = D.signProduct (fun a => e (D.act s⁻¹ a)) := by
  simp only [signProduct, Finset.smul_prod', smul_pow', D.smul_analyticSign]
  refine Finset.prod_nbij' (D.act s) (D.act s⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    rw [map_inv]
    exact Equiv.symm_apply_apply _ _
  · intro a _
    rw [map_inv]
    exact Equiv.apply_symm_apply _ _
  · intro a _
    simp

theorem signProduct_pairs (p : D.Gauge) (e : R → ℕ) :
    D.signProduct e =
      ∏ a ∈ allR with a ∈ p.pos, D.analyticSign a ^ ((e a + e (D.neg a)) % 2) := by
  rw [signProduct, ← Finset.prod_filter_mul_prod_filter_not allR (· ∈ p.pos)]
  have hn : (∏ a ∈ allR with a ∉ p.pos, D.analyticSign a ^ e a) =
      ∏ a ∈ allR with a ∈ p.pos, D.analyticSign a ^ e (D.neg a) := by
    refine Finset.prod_nbij' D.neg D.neg ?_ ?_ (fun a _ => D.invol a)
      (fun a _ => D.invol a) ?_
    · intro a ha
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and, p.flip] at ha ⊢
      exact ha
    · intro a ha
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
        p.flip, not_not] at ha ⊢
      exact ha
    · intro a _
      rw [D.invol, D.analyticSign_neg]
  rw [hn, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [← pow_add, D.analyticSign_pow_mod]

theorem signProduct_eq (p : D.Gauge) {e e' : R → ℕ}
    (h : ∀ a, (e a + e (D.neg a)) % 2 = (e' a + e' (D.neg a)) % 2) :
    D.signProduct e = D.signProduct e' := by
  rw [D.signProduct_pairs p e, D.signProduct_pairs p e']
  exact Finset.prod_congr rfl fun a _ => by rw [h a]

def analyticTits (p : D.Gauge) (s t : K ≃ₐ[F] K) : AnalyticDual (torusAction F K T) :=
  (AnalyticDual.character _).symm (D.titsValue p (s, t))

theorem analyticTits_eq (p : D.Gauge) (s t : K ≃ₐ[F] K) :
    D.analyticTits p s t = D.signProduct fun a =>
      ind (cocycleCond (a ∈ p.pos) (D.act s⁻¹ a ∈ p.pos) (D.act (s * t)⁻¹ a ∈ p.pos)) := by
  unfold analyticTits titsValue
  rw [D.signProduct_filter]
  rfl

theorem gaugeChange_eq (p q : D.Gauge) (s : K ≃ₐ[F] K) :
    D.gaugeChange p q s = D.signProduct fun a =>
      ind (signCond (a ∈ p.pos) (D.act s⁻¹ a ∈ p.pos) (a ∈ q.pos) (D.act s⁻¹ a ∈ q.pos)) := by
  unfold gaugeChange
  rw [D.signProduct_filter]
  rfl

private theorem cocycle_parity (a b c d : Prop) :
    (ind (cocycleCond a b c) + ind (cocycleCond a c d) +
      (ind (cocycleCond (¬a) (¬b) (¬c)) + ind (cocycleCond (¬a) (¬c) (¬d)))) % 2 =
    (ind (cocycleCond b c d) + ind (cocycleCond a b d) +
      (ind (cocycleCond (¬b) (¬c) (¬d)) + ind (cocycleCond (¬a) (¬b) (¬d)))) % 2 := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp [ind, cocycleCond, *]

private theorem transition_parity (a b c d e f : Prop) :
    (ind (signCond a b c d) + ind (signCond c d e f) +
      (ind (signCond (¬a) (¬b) (¬c) (¬d)) + ind (signCond (¬c) (¬d) (¬e) (¬f)))) % 2 =
    (ind (cocycleCond a c e) + ind (signCond a b e f) + ind (cocycleCond b d f) +
      (ind (cocycleCond (¬a) (¬c) (¬e)) + ind (signCond (¬a) (¬b) (¬e) (¬f)) +
        ind (cocycleCond (¬b) (¬d) (¬f)))) % 2 := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> by_cases f <;>
    simp [ind, signCond, cocycleCond, *]

private theorem act_inv_inv (s t : K ≃ₐ[F] K) (a : R) :
    D.act t⁻¹ (D.act s⁻¹ a) = D.act (s * t)⁻¹ a := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_inv_rev]

theorem analyticTits_cocycle (p : D.Gauge) (s t u : K ≃ₐ[F] K) :
    D.analyticTits p s t * D.analyticTits p (s * t) u =
      s • D.analyticTits p t u * D.analyticTits p s (t * u) := by
  simp only [D.analyticTits_eq, D.smul_signProduct, D.signProduct_mul]
  apply D.signProduct_eq p
  intro a
  simp only [D.act_inv_inv, mul_assoc, D.commute, p.flip]
  exact cocycle_parity _ _ _ _

theorem gaugeChange_differential (p q : D.Gauge) (s t : K ≃ₐ[F] K) :
    D.analyticTits p s t * D.gaugeChange p q (s * t) =
      D.gaugeChange p q s * (s • D.gaugeChange p q t) * D.analyticTits q s t := by
  have h : D.gaugeChange p q s * (s • D.gaugeChange p q t) * D.gaugeChange p q (s * t) =
      D.analyticTits p s t * D.analyticTits q s t := by
    simp only [D.analyticTits_eq, D.gaugeChange_eq, D.smul_signProduct, D.signProduct_mul]
    apply D.signProduct_eq p
    intro a
    simp only [D.act_inv_inv, D.commute, AdmissibleSet.Gauge.flip]
    exact parity_identity _ _ _ _ _ _ _ _ _ _ _ _ Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl
  have ht : (D.analyticTits q s t)⁻¹ = D.analyticTits q s t := by
    rw [D.analyticTits_eq, D.signProduct_inv]
  have hg : (D.gaugeChange p q (s * t))⁻¹ = D.gaugeChange p q (s * t) := by
    rw [D.gaugeChange_eq, D.signProduct_inv]
  have hc := inv_mul_cancel (D.gaugeChange p q (s * t))
  rw [hg] at hc
  rw [← mul_inv_eq_iff_eq_mul, ht, mul_right_comm, ← h, mul_assoc _ (D.gaugeChange p q (s * t)), hc, mul_one]

theorem gaugeChange_mul (p q r : D.Gauge) :
    ∃ a : AnalyticDual (torusAction F K T), ∀ s,
      D.gaugeChange p q s * D.gaugeChange q r s = a * D.gaugeChange p r s * (s • a⁻¹) := by
  refine ⟨D.signProduct (fun a => ind (cocycleCond (a ∈ p.pos) (a ∈ q.pos) (a ∈ r.pos))), ?_⟩
  intro s
  simp only [D.gaugeChange_eq, D.signProduct_inv, D.smul_signProduct, D.signProduct_mul]
  apply D.signProduct_eq p
  intro a
  simp only [D.commute, AdmissibleSet.Gauge.flip]
  exact transition_parity _ _ _ _ _ _

end CoverDatum

end Langlands.Endoscopy.Cover
