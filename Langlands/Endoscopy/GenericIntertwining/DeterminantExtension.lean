import Langlands.Endoscopy.GenericIntertwining.GradedDeterminant
import Langlands.Endoscopy.GenericIntertwining.IntegralDescent

/-! # Extending block heights via determinants on the separating Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ArthurNormalization

variable {G : Type*} [Group G] {kind : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame kind n k G} {T M : Subgroup G} {L : Levi kind n}
    {ι : Type*} [Fintype ι] {wt : ι → Lattice n} {A : M →* Multiplicative (ι → ℤ)}
    {ν : kˣ →* Multiplicative ℤ} {ϖ : kˣ} {q qF : ℝ} {e : ℕ}

namespace ArthurNormalization

/-- The power relating the two residue cardinalities multiplies the
integer height in the pairing on base-field torus points. -/
theorem ExponentsMatch.coordinate (h : ExponentsMatch U L A q qF ϖ wt)
    (hu : U.Faithful) (hq : q = qF ^ e) (hf : 1 < qF)
    (m : M) {y : Lattice n} (hy : y ∈ L.splitCenter) (hm : U.read m.val = torus kind k y ϖ)
    (i : ι) : dotProduct (wt i) y = (e : ℤ) * (A m).toAdd i := by
  classical
  obtain ⟨m', hm', he⟩ := h.2 y hy
  have heq : m' = m := Subtype.ext (hu.1 (hm'.trans hm.symm))
  subst m'
  have h₁ := he (fun j => if j = i then 1 else 0)
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hq, Real.log_pow] at h₁
  have h₂ : Real.exp (-(↑((A m).toAdd i) : ℝ) * (e * Real.log qF)) =
      Real.exp (-(↑(dotProduct (wt i) y) : ℝ) * Real.log qF) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_intCast, Complex.ofReal_natCast] using h₁
  have h₃ := Real.exp_injective h₂
  have h₄ : (↑(dotProduct (wt i) y) : ℝ) = e * ((A m).toAdd i : ℝ) := by
    apply mul_right_cancel₀ (Real.log_pos hf).ne'
    linear_combination h₃
  exact_mod_cast h₄

variable [TopologicalSpace G] {Q R : LeviParabolic M}

/-- A common closed overgroup with a continuous projection to the
larger Levi fixing the smaller one. -/
def CommonProjection (Q R : LeviParabolic M) (T : Subgroup G) : Prop :=
  ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∃ hQ : Q.P ≤ H, R.P ≤ H ∧
    ∃ p : H →* T, Continuous p ∧
      ∀ m : M, (p (Subgroup.inclusion (Q.split.levi_le.trans hQ) m)).val = m.val

variable [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]

omit [Fintype ι] [IsTopologicalGroup G] in
private def combined (A : M →* Multiplicative (ι → ℤ)) (i j : ι) (a b c : ℤ) :
    M →* Multiplicative ℤ where
  toFun m := Multiplicative.ofAdd (a * (b * (A m).toAdd j - c * (A m).toAdd i))
  map_one' := by simp
  map_mul' m m' := by
    apply Multiplicative.toAdd.injective
    simp only [map_mul, toAdd_mul, Pi.add_apply, toAdd_ofAdd]
    ring

set_option maxHeartbeats 650000 in
theorem CommonProjection.extendsCentral (p : CommonProjection Q R T)
    (hu : U.Faithful) (hu' : Continuous U.read) (h : ExponentsMatch U L A q qF ϖ wt)
    (hq : q = qF ^ e) (he : e ≠ 0) (hf : 1 < qF) (hv : (ν ϖ).toAdd ≠ 0)
    (hc : Continuous ν) (hA : Continuous A) (hg : TorusGeneration U L M ϖ)
    (hQ : Jacquet.Localization.IsLimitOfCompactSubgroups Q.N)
    (hR : Jacquet.Localization.IsLimitOfCompactSubgroups R.N) : Q.ExtendsCentral R A U T wt := by
  intro i j b c hx
  obtain ⟨H, hH, h₁, h₂, p, hp, hm⟩ := p
  let r : ℤ := if kind = .linear then 1 else 2
  let a := r * (e : ℤ) * (ν ϖ).toAdd
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by unfold r; split <;> decide)
    (by exact_mod_cast he)) hv
  apply LeviParabolic.HeightExtension.of_multiple ha _ hQ hR
  let φ := ν.comp ((hx.gradedDet hu hv).comp p)
  have hφ : Continuous φ := hc.comp ((hx.continuous_gradedDet hu hv hu').comp hp)
  let l := Subgroup.inclusion (Q.split.levi_le.trans h₁)
  refine ⟨H, hH, h₁, h₂, φ, hφ, ?_⟩
  have hψ : Continuous (combined A i j a b c) := by
    exact (continuous_of_discreteTopology (f := fun v : Multiplicative (ι → ℤ) =>
      Multiplicative.ofAdd (a * (b * v.toAdd j - c * v.toAdd i)))).comp hA
  have heq : φ.comp l = combined A i j a b c := by
    apply hg.agree (hφ.comp (continuous_subtype_val.subtype_mk _)) hψ
    intro m y hy hy'
    have htor : U.read (p (l m)).val = torus kind k y ϖ := (congrArg U.read (hm m)).trans hy'
    apply Multiplicative.toAdd.injective
    change (ν (hx.gradedDet hu hv (p (l m)))).toAdd = a * (b * (A m).toAdd j - c * (A m).toAdd i)
    rw [hx.gradedDet_torus hu hv _ htor, map_zpow, toAdd_zpow, smul_eq_mul, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      h.coordinate hu hq hf m hy hy' i, h.coordinate hu hq hf m hy hy' j]
    unfold a r
    ring
  exact fun m => congrArg Multiplicative.toAdd (DFunLike.congr_fun heq m)

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
