import Langlands.Endoscopy.Weighted.RegularExclusion
import Langlands.Endoscopy.Weighted.MatchingRegroupingProof
import Langlands.Endoscopy.Weighted.RegularNormalizationProof

/-! # Matching-class multiplicities for the surviving twists -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

open MatchingFibresCount
open scoped Classical

universe u v w t e l s

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (P : InducedRegular.{u,v,w,t,e,l} F) (j : P.L.rows.regular) (ι : Fin n → Type s)

/-- A descent family indexed by the surviving twists, each with its
own rational classes. The element `g` carries the original representative
to the descended representative under right conjugation. -/
structure SurvivingClasses where
  pos : 0 < n
  I : Fin n → Subgroup P.R.G
  N : Fin n → Subgroup P.R.G
  ϕ : (Σ y, ι y) → P.R.X
  family : DescentFamily P.R.space P.M Sigma.fst ϕ I N
  size : ∀ y, (N y).relIndex (I y) = n
  label : (Σ y, ι y) → P.Rep j
  g : (Σ y, ι y) → P.R.G
  mem : ∀ q, g q ∈ P.M
  move : ∀ q, P.R.space.conj (g q) ((P.sums j).δ (label q)) = ϕ q
  connected : ∀ q, ((P.sums j).connected (label q)).map (MulAut.conj (g q)⁻¹).toMonoidHom =
    P.R.space.centralizer (ϕ q) ⊓ N q.1
  locus : ∀ q, ϕ q ∈ P.locus j
  misses : ∀ r, (∀ q, label q ≠ r) →
    ∀ h, P.R.space.conj h ((P.sums j).δ r) ∉ P.R.coset

namespace SurvivingClasses

variable {P j ι} (D : SurvivingClasses P j ι)

def index (q : Σ y, ι y) : ℕ :=
  (P.R.space.centralizer (D.ϕ q) ⊓ D.N q.1).relIndex (P.R.space.centralizer (D.ϕ q) ⊓ P.M)

theorem label_eq {q : Σ y, ι y} {r : P.Rep j}
    (h : P.R.space.IsConjugate P.M ((P.sums j).δ r) (D.ϕ q)) : D.label q = r :=
  (P.sums j).reps.separates _ _ (isConjugate_trans _ ⟨_, D.mem q, D.move q⟩
    (isConjugate_symm _ h))

theorem map_full (q : Σ y, ι y) :
    (P.R.space.centralizer ((P.sums j).δ (D.label q))).map (MulAut.conj (D.g q)⁻¹).toMonoidHom =
      P.R.space.centralizer (D.ϕ q) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    change P.R.space.conj x ((P.sums j).δ (D.label q)) = _ at hx
    change P.R.space.conj ((D.g q)⁻¹ * x * ((D.g q)⁻¹)⁻¹) (D.ϕ q) = D.ϕ q
    rw [← D.move, ← P.R.space.conj_mul, inv_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel, one_mul, P.R.space.conj_mul, hx]
  · intro ha
    change P.R.space.conj a (D.ϕ q) = D.ϕ q at ha
    refine ⟨D.g q * a * (D.g q)⁻¹, ?_, ?_⟩
    · change P.R.space.conj _ ((P.sums j).δ (D.label q)) = _
      rw [P.R.space.conj_mul, P.R.space.conj_mul, D.move, ha, ← D.move,
        ← P.R.space.conj_mul, mul_inv_cancel, conj_one]
    · change (D.g q)⁻¹ * (D.g q * a * (D.g q)⁻¹) * ((D.g q)⁻¹)⁻¹ = a
      group

theorem index_eq (q : Σ y, ι y) :
    D.index q = ((P.sums j).connected (D.label q)).relIndex
      (P.R.space.centralizer ((P.sums j).δ (D.label q))) := by
  have hle := (componentIndex P.A P.R _ P.M P.split ((P.sums j).connected (D.label q))
    (P.abelian j (D.label q)) (P.contains j (D.label q)) P.levi.ge).1
  have hz : P.R.space.centralizer (D.ϕ q) ≤ P.M := by
    rw [← D.map_full]
    rintro _ ⟨x, hx, rfl⟩
    exact P.M.mul_mem (P.M.mul_mem (P.M.inv_mem (D.mem q)) (hle hx))
      (P.M.inv_mem (P.M.inv_mem (D.mem q)))
  unfold index
  rw [inf_eq_left.mpr hz, ← D.connected, ← D.map_full]
  exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (D.g q)⁻¹).injective

theorem index_ne (q : Σ y, ι y) : D.index q ≠ 0 :=
  (D.index_eq q).symm ▸ (P.sums j).finiteIndex (D.label q)

theorem missed_integral (h : P.Comparison) (r : P.Rep j) (hr : ∀ q, D.label q ≠ r) :
    (P.sums j).integral r = 0 := by
  rw [← h.integral]
  exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{u,v,t,e,l} F P.R P.top
    (Submodule.subset_span ⟨_, _, _, P.integrals j r, D.misses r hr⟩))

/-- Isolate a single group class before applying the multiplicity formula. -/
theorem fibre [∀ y, Fintype (ι y)] (h : P.Comparison) (r : P.Rep j) :
    P.transferTerm j r = (n : ℂ)⁻¹ * ∑ q,
      if D.label q = r then (D.index q : ℂ) * P.transferTerm j (D.label q) else 0 := by
  let Δ (k : P.Rep j) := if k = r then (P.sums j).factor k else 0
  let T (q : Σ y, ι y) := if D.label q = r then P.transferTerm j (D.label q) else 0
  have hc : Nat.card { _y : Fin n // True } = n := by
    simp [Nat.card_eq_fintype_card]
  have he := matchingRegroupingStatement_holds P.R.space P.M (P.locus j)
    (P.sums j).δ (P.sums j).connected Δ (P.sums j).integral Sigma.fst D.ϕ D.I D.N
    (fun q => P.R.space.centralizer (D.ϕ q) ⊓ D.N q.1) (fun _ => True) T
    (P.sums j).reps D.family (fun _ => rfl) (fun y _ => (D.size y).trans hc.symm)
    (fun q _ => D.index_ne q) (fun q _ => D.locus q)
    (fun k hk => mul_eq_zero_of_right _ (D.missed_integral h k (by
      intro q heq
      subst k
      exact hk q trivial ⟨_, D.mem q, D.move q⟩)))
    (fun k q _ hk => by
      rw [← D.label_eq hk]
      simp only [T, Δ, InducedRegular.transferTerm, ite_mul, zero_mul, ite_div, zero_div])
  rw [hc] at he
  simp only [transferredRegularSum, Δ, ite_mul, zero_mul, ite_div, zero_div,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.filter_true] at he
  refine he.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change (D.index q : ℂ) / (n : ℂ) * T q = _
  by_cases hq : D.label q = r
  · simp only [T, hq, ite_true, div_eq_mul_inv]
    ring
  · simp [T, hq]

end SurvivingClasses
end Langlands.Endoscopy.Weighted.Unramified
